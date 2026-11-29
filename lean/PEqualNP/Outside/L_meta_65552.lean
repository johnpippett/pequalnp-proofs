import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65552

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 0]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [6, 21]⟩, ⟨GateOp.and, [22, 19]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359362 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65552

theorem PEqualNP.Outside.L_meta_65552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359362 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65552.witness, PEqualNP.Outside.L_meta_65552.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65552.witness_represents⟩
