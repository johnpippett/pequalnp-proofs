import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64404

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195686 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64404

theorem PEqualNP.Outside.L_meta_64404 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18195686 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64404.witness, PEqualNP.Outside.L_meta_64404.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64404.witness_represents⟩
