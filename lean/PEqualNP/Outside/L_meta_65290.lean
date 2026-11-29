import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65290

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [3, 17]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 20]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447143 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65290

theorem PEqualNP.Outside.L_meta_65290 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447143 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65290.witness, PEqualNP.Outside.L_meta_65290.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65290.witness_represents⟩
