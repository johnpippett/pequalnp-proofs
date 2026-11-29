import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65544

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [6, 10]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358375 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65544

theorem PEqualNP.Outside.L_meta_65544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358375 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65544.witness, PEqualNP.Outside.L_meta_65544.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65544.witness_represents⟩
