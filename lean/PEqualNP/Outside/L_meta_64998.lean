import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64998

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366947 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64998

theorem PEqualNP.Outside.L_meta_64998 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366947 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64998.witness, PEqualNP.Outside.L_meta_64998.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64998.witness_represents⟩
