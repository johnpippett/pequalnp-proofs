import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65548

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [14, 10]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.and, [16, 11]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358439 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65548

theorem PEqualNP.Outside.L_meta_65548 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358439 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65548.witness, PEqualNP.Outside.L_meta_65548.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65548.witness_represents⟩
