import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65494

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [22, 20]⟩, ⟨GateOp.and, [23, 19]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356290 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65494

theorem PEqualNP.Outside.L_meta_65494 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20356290 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65494.witness, PEqualNP.Outside.L_meta_65494.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65494.witness_represents⟩
