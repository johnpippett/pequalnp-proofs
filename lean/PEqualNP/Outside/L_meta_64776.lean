import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64776

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [17, 17]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.or, [23, 17]⟩], 24⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326723 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64776

theorem PEqualNP.Outside.L_meta_64776 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18326723 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64776.witness, PEqualNP.Outside.L_meta_64776.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64776.witness_represents⟩
