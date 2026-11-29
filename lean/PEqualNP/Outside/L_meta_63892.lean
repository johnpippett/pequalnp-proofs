import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63892

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079459 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63892

theorem PEqualNP.Outside.L_meta_63892 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079459 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63892.witness, PEqualNP.Outside.L_meta_63892.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63892.witness_represents⟩
