import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63612

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [12, 7]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [11, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096417 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63612

theorem PEqualNP.Outside.L_meta_63612 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096417 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63612.witness, PEqualNP.Outside.L_meta_63612.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63612.witness_represents⟩
