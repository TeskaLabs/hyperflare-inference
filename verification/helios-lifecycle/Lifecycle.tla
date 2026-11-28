---------------------------- MODULE Lifecycle ----------------------------
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS MaxSubmissions, MaxGeneration
VARIABLE state

Slots == {0, 1}
Free == 0
Live == 1
Retiring == 2

Members(mask) == CASE mask = 1 -> {0}
                  [] mask = 2 -> {1}
                  [] mask = 3 -> Slots
Mask(members) == (IF 0 \in members THEN 1 ELSE 0)
                + (IF 1 \in members THEN 2 ELSE 0)

Initial == [submitted |-> 0, completed |-> 0,
            phase |-> [s \in Slots |-> Live],
            generation |-> [s \in Slots |-> 1],
            lastUse |-> [s \in Slots |-> 0], queue |-> <<>>,
            failed |-> [s \in Slots |-> 0]]
Init == state = Initial

Admit(before, after, slot) ==
    /\ before.phase[slot] = Free
    /\ before.generation[slot] < MaxGeneration
    /\ after = [before EXCEPT !.phase[slot] = Live,
                             !.generation[slot] = @ + 1]

Commit(before, after, mask, barrier) ==
    LET selected == Members(mask)
        fence == before.submitted + 1
        pending == [fence |-> fence, members |-> selected,
                    generation |-> [s \in selected |-> before.generation[s]],
                    barrier |-> barrier]
    IN /\ before.submitted < MaxSubmissions
       /\ Len(before.queue) < 2
       /\ \A s \in selected : before.phase[s] = Live
       /\ \A i \in 1..Len(before.queue) : before.queue[i].barrier = 0
       /\ barrier = 0 \/ Len(before.queue) = 0
       /\ after = [before EXCEPT !.submitted = fence,
                      !.lastUse = [s \in Slots |->
                          IF s \in selected THEN fence ELSE before.lastUse[s]],
                      !.queue = Append(@, pending)]

\* A frame completes at its fence. A frame whose Engram gather failed retires every
\* lane as a device error: the lane's request stays owned through its last use and is
\* retired by Cancel once no submitted frame references it, emitting no token and
\* publishing no snapshot. The failure is sticky per request: a frame that was already
\* submitted for a request whose earlier frame failed withholds that lane too, because
\* the graph ran on zeroed rows and none of its results may be delivered. A freed slot
\* clears the failure, so a re-admitted request is not withheld by an earlier outage.
Complete(before, after, frameFailed) ==
    /\ Len(before.queue) > 0
    /\ frameFailed \in 0..1
    /\ LET fence == Head(before.queue).fence
           members == Head(before.queue).members
           withheld == {s \in members : frameFailed = 1 \/ before.failed[s] = 1}
           released == {s \in Slots : before.phase[s] = Retiring
                                     /\ before.lastUse[s] <= fence}
       IN after = [before EXCEPT !.completed = fence,
                            !.queue = Tail(@),
                            !.failed = [s \in Slots |->
                                IF s \in released THEN 0
                                ELSE IF s \in withheld THEN 1
                                ELSE before.failed[s]],
                            !.phase = [s \in Slots |->
                                IF s \in released THEN Free ELSE before.phase[s]],
                            !.lastUse = [s \in Slots |->
                                IF s \in released THEN 0 ELSE before.lastUse[s]]]

Cancel(before, after, slot) ==
    /\ before.phase[slot] = Live
    /\ LET waiting == before.lastUse[slot] > before.completed
       IN after = [before EXCEPT !.phase[slot] = IF waiting THEN Retiring ELSE Free,
                                !.lastUse[slot] = IF waiting THEN @ ELSE 0,
                                !.failed[slot] = IF waiting THEN @ ELSE 0]

UnconfirmedDrain(before, after) == after = before
ConfirmedDrain(before, after) ==
    after = [before EXCEPT !.completed = before.submitted, !.queue = <<>>,
                          !.phase = [s \in Slots |-> Free],
                          !.lastUse = [s \in Slots |-> 0],
                          !.failed = [s \in Slots |-> 0]]

Next == (\E s \in Slots : Admit(state, state', s))
     \/ (\E mask \in 1..3, barrier \in 0..1 : Commit(state, state', mask, barrier))
     \/ (\E frameFailed \in 0..1 : Complete(state, state', frameFailed))
     \/ (\E s \in Slots : Cancel(state, state', s))
     \/ UnconfirmedDrain(state, state')
     \/ ConfirmedDrain(state, state')

TypeOK == /\ state.submitted \in 0..MaxSubmissions
          /\ state.completed \in 0..state.submitted
          /\ state.phase \in [Slots -> {Free, Live, Retiring}]
          /\ state.generation \in [Slots -> 1..MaxGeneration]
          /\ state.lastUse \in [Slots -> 0..state.submitted]
          /\ state.failed \in [Slots -> 0..1]
          /\ Len(state.queue) <= 2

OrderedCompletions ==
    /\ \A i \in 1..Len(state.queue) :
        state.completed < state.queue[i].fence
        /\ state.queue[i].fence <= state.submitted
    /\ \A i \in 1..(Len(state.queue) - 1) :
        state.queue[i].fence < state.queue[i + 1].fence

QueuedReferencesRetainOwnership ==
    \A i \in 1..Len(state.queue) :
        \A s \in state.queue[i].members :
            /\ state.phase[s] # Free
            /\ state.generation[s] = state.queue[i].generation[s]
            /\ state.lastUse[s] >= state.queue[i].fence

RetirementWaitsForCompletion ==
    \A s \in Slots : state.phase[s] = Retiring => state.lastUse[s] > state.completed

FeedbackIsExclusive ==
    \A i \in 1..Len(state.queue) : state.queue[i].barrier = 1 => Len(state.queue) = 1

\* A device-error request is owned through every queued frame that still references it:
\* a failed frame, and frames already submitted for its requests, retire the request only
\* after their fences complete, so the slot cannot be freed or reused while they are queued.
FailedRequestStaysOwnedThroughItsFrames ==
    \A s \in Slots : state.failed[s] = 1 =>
        \A i \in 1..Len(state.queue) :
            s \in state.queue[i].members => state.lastUse[s] >= state.queue[i].fence

\* A freed slot clears the failure, so a re-admitted request in that slot is not withheld
\* by an earlier outage.
FailedClearedOnFree ==
    \A s \in Slots : state.phase[s] = Free => state.failed[s] = 0

QueueFence(st, i) == IF i <= Len(st.queue) THEN st.queue[i].fence ELSE 0
QueueMask(st, i) == IF i <= Len(st.queue) THEN Mask(st.queue[i].members) ELSE 0
QueueBarrier(st, i) == IF i <= Len(st.queue) THEN st.queue[i].barrier ELSE 0

Projection(st) == <<st.submitted, st.completed, st.phase[0], st.phase[1],
                    st.generation[0], st.generation[1], st.lastUse[0], st.lastUse[1],
                    QueueFence(st, 1), QueueFence(st, 2),
                    QueueMask(st, 1), QueueMask(st, 2),
                    QueueBarrier(st, 1), QueueBarrier(st, 2),
                    st.failed[0], st.failed[1]>>

Decode(v) ==
    LET generation == [s \in Slots |-> v[5 + s]]
        entry(i) == [fence |-> v[8 + i], members |-> Members(v[10 + i]),
                     generation |-> [s \in Members(v[10 + i]) |-> generation[s]],
                     barrier |-> v[12 + i]]
    IN [submitted |-> v[1], completed |-> v[2],
        phase |-> [s \in Slots |-> v[3 + s]], generation |-> generation,
        lastUse |-> [s \in Slots |-> v[7 + s]],
        queue |-> IF v[9] = 0 THEN <<>>
                  ELSE IF v[10] = 0 THEN <<entry(1)>> ELSE <<entry(1), entry(2)>>,
        failed |-> [s \in Slots |-> v[15 + s]]]

AllowedEdge(edge) ==
    LET before == Decode(edge[1])
        action == edge[2]
        after == Decode(edge[3])
    IN /\ Projection(before) = edge[1]
       /\ Projection(after) = edge[3]
       /\ CASE action[1] = 1 -> Admit(before, after, action[2])
         [] action[1] = 2 -> Commit(before, after, action[2], action[3])
         [] action[1] = 3 -> Complete(before, after, 0)
         [] action[1] = 4 -> Cancel(before, after, action[2])
         [] action[1] = 5 -> UnconfirmedDrain(before, after)
         [] action[1] = 6 -> ConfirmedDrain(before, after)
         [] action[1] = 7 -> Complete(before, after, 1)
         [] OTHER -> FALSE

Spec == Init /\ [][Next]_state
=============================================================================
