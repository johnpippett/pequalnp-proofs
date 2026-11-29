import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64970

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [15, 4]⟩, ⟨GateOp.and, [16, 5]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333126 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64970

theorem PEqualNP.Outside.L_meta_64970 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18333126 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64970.witness, PEqualNP.Outside.L_meta_64970.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64970.witness_represents⟩
