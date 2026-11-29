import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64834

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328803 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64834

theorem PEqualNP.Outside.L_meta_64834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328803 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64834.witness, PEqualNP.Outside.L_meta_64834.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64834.witness_represents⟩
