import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64148

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [15, 2]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126945 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64148

theorem PEqualNP.Outside.L_meta_64148 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126945 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64148.witness, PEqualNP.Outside.L_meta_64148.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64148.witness_represents⟩
