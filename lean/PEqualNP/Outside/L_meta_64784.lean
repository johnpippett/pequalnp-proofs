import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64784

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326755 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64784

theorem PEqualNP.Outside.L_meta_64784 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326755 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64784.witness, PEqualNP.Outside.L_meta_64784.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64784.witness_represents⟩
