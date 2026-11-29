import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64246

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18159780 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64246

theorem PEqualNP.Outside.L_meta_64246 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18159780 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64246.witness, PEqualNP.Outside.L_meta_64246.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64246.witness_represents⟩
