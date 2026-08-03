module
public import Autoinc.Language.StackStructured.Semantics

@[expose] public section



/-

done_done:
  block {       [1]      | [2]      | [+1]
      push 3
      add
  }             done [4] | done [5] | done_done [+1]
  push 1
  add           [5]      | [6]      | [+1]


br_done 0
  block {       [t,1]    | [f,2]    | [neg,+1]
    jump_if 0                         [1] ⨁ [+1]   jump_if_true [1]
    push 3
    add                               [5]
  }             br 0 [1] | done [5] | br_done 0 [5] => [5] ⊖ [1] => [+4]
  push 1
  add           [2]      | [6]      | [+4]

br_done 1
  block {
    block {       [t,1]    | [f,2]    | [neg,+1]
      jump_if 1                         [1] ⨁ [+1]   jump_if_true [1]
      push 3
      add                               [5]
    }             br 1 [1] | done [5] | br_done 1 [5]
    push 1
    add                    | [6]      | [6]
  }               br 0 [1] | done [6] | br_done 0 [6] => [6] ⊖ [1] => [+5]

done_br 0
  block {       [f,1]    | [t,2]    | [neg,+1]
    jump_if 0                                         jump_if_false [1] (done [4])
    push 3
    add
  }             done [4] | br 0 [2] | done_br 0 ([1] ⨁ [+1]) => [2] ⊖ [4] = [-2]
  push 1
  add           [5]      | [3]      | [-2]

done_br 1
  block {
    block {       [f,1]    | [t,2]    | [neg,+1]
      jump_if 1                                         jump_if_false [1] (done [4])
      push 3
      add
    }             done [4] | br 1 [2] | done_br 1 ([1] ⨁ [+1])
    push 1
    add           [5]      |          | [-2]
  }               done [5] | br 0 [2] | done_br 0 ([1] ⨁ [+1]) => [2] ⊖ [5] = [-3]

rnew ⊖ rold0
(rold0 ⨁ (rnew ⊖ rold0)) ⊖ rold1 = rnew ⊖ rold1

-/


section Example1

macro "simp_bind" : tactic =>
  `(tactic| try simp; constructor <;> rfl)

variable {Tr} [LawfulTrace Tr]
open Result ΔResult Trace LawfulTrace

/-
br_done 1
  block {
    block {       [t,1]    | [f,2]    | [neg,+1]
      jump_if 1                         [1] ⨁ [+1]   jump_if_true [1]
      push 3
      add                               [5]
    }             br 1 [1] | done [5] | br_done 1 [5]
    push 1
    add                    | [6]      | [6]
  }               br 0 [1] | done [6] | br_done 0 [6] => [6] ⊖ [1] => [+5]
-/
@[simp] def prog : Prog :=
  [ block
    [ block
        [ jump_if 1,
          push 3,
          add
        ]
        [tint]
    , push 1
    , add
    ]
    [tint],
    push 3,
    add
  ]

namespace LR
-- Left-to-right direction : [t,1] => [f,2]

@[simp] def ch0 : DiffCache Tr := Cache.mk {}
@[simp] def ch1 : DiffCache Tr := ch0
  |>.insert (enter (enter init)) (CacheEntry.jump_if_true QStore.empty [vint 1])
  |>.insert (enter init) (CacheEntry.escalate)
  |>.insert init (CacheEntry.done [vint 1] QStore.empty)

example : Run (Point.init prog) (Trace.init : Tr) (Cache.mk {}) QStore.empty [vbool true, vint 1] (done [vint 4] QStore.empty) ch1 := by
  apply Run.block_break; simp_bind
  · apply Run.block_escalate; simp_bind
    · apply Run.jump_if_true; simp
  · apply Run.step; simp
    · apply Step.push; simp_bind
    · apply Run.step; simp
      · apply Step.add; simp_bind
      · apply Run.terminate; simp


@[simp] def ch2 : DiffCache Tr := ch1
  |>.insert (enter (enter init)) (CacheEntry.jump_if_false (QStore.empty ⨁ ΔQStore.empty) ([vint 1] ⨁ [Δint 1]))
  |>.insert (enter init) (CacheEntry.done [vint 5] (QStore.empty ⨁ ΔQStore.empty))
  |>.insert init (CacheEntry.done ([vint 1] ⨁ [Δint 5]) (QStore.empty ⨁ ΔQStore.empty))


example : ΔRun (Point.init prog) (Trace.init : Tr) ch1 ΔQStore.empty [Δbool ΔBool.flip, Δint 1] (Δdone [Δint 5] ΔQStore.empty) ch2 := by
  apply ΔRun.block_done_done; simp_bind; simp_bind
  · apply ΔRun.block_escalate_done
    · simp_bind
    · simp; rw [Cache.insert_diff]; simp; grind [not_prefix_enter_init]
    · apply ΔRun.jump_if_true_flip; simp_bind
      · simp; repeat rw [Cache.insert_diff]; rw [Cache.insert_diff]; simp_bind; all_goals grind [enter_inj, not_prefix_enter_init]
      · apply Run.step; simp
        · apply Step.push; simp_bind
        · apply Run.step; simp
          · apply Step.add; simp_bind
          · apply Run.terminate; simp
    · apply Run.step; simp
      · apply Step.push; simp_bind
      · apply Run.step; simp
        · apply Step.add; simp_bind
        · apply Run.terminate; simp
  · simp only [QStore.empty_patch, QStore.empty_diff]
    apply ΔRun.step; simp
    · apply ΔStep.push; simp_bind
    · apply ΔRun.step; simp
      · apply ΔStep.add; simp_bind
      · apply ΔRun.terminate; simp

end LR


namespace RL
-- Right-to-left direction : [f,2] => [t,1]

@[simp] def ch0 : DiffCache Tr := Cache.mk {}
@[simp] def ch1 : DiffCache Tr := ch0
  |>.insert (enter (enter init)) (CacheEntry.jump_if_false QStore.empty [vint 2])
  |>.insert (enter init) (CacheEntry.done [vint 5] QStore.empty)
  |>.insert init (CacheEntry.done [vint 6] QStore.empty)

example : Run (Point.init prog) (Trace.init : Tr) (Cache.mk {}) QStore.empty [vbool false, vint 2] (done [vint 9] QStore.empty) ch1 := by
  apply Run.block_done; simp_bind
  · apply Run.block_done; simp_bind
    · apply Run.jump_if_false; simp_bind
      · apply Run.step; simp
        · apply Step.push; simp_bind
        · apply Run.step; simp
          · apply Step.add; simp_bind
          · apply Run.terminate; simp
    · apply Run.step; simp
      · apply Step.push; simp_bind
      · apply Run.step; simp
        · apply Step.add; simp_bind
        · apply Run.terminate; simp
  · apply Run.step; simp
    · apply Step.push; simp_bind
    · apply Run.step; simp
      · apply Step.add; simp_bind
      · apply Run.terminate; simp



@[simp] def ch2 : DiffCache Tr := ch1
  |>.insert (enter (enter init)) (CacheEntry.jump_if_true (QStore.empty ⨁ ΔQStore.empty) ([vint 2] ⨁ [Δint (-1)]))
  |>.insert (enter init) (CacheEntry.escalate)
  |>.insert init (CacheEntry.done ([vint 6] ⨁ [Δint (-5)]) (QStore.empty ⨁ ΔQStore.empty))


example : ΔRun (Point.init prog) (Trace.init : Tr) ch1 ΔQStore.empty [Δbool ΔBool.flip, Δint (-1)] (Δdone [Δint (-5)] ΔQStore.empty) ch2 := by
  apply ΔRun.block_done_break; simp_bind; simp_bind
  · apply ΔRun.block_done_escalate
    · simp_bind
    · simp; rw [Cache.insert_diff]; simp_bind; grind [not_prefix_enter_init]
    · apply ΔRun.jump_if_false_flip (stk := [vint 2]); simp
      · simp; repeat rw [Cache.insert_diff]; rw [Cache.insert_diff]; simp [Cache.insert_same]; all_goals grind [enter_inj, not_prefix_enter_init]
  · simp only [QStore.empty_patch, QStore.empty_diff]
    apply ΔRun.step; simp
    · apply ΔStep.push; simp_bind
    · apply ΔRun.step; simp
      · apply ΔStep.add; simp_bind
      · apply ΔRun.terminate; simp

end RL


end Example1
