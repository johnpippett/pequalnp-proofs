import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65792

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.and, [22, 19]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395427 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65792

theorem PEqualNP.Outside.L_meta_65792 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395427 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65792.witness, PEqualNP.Outside.L_meta_65792.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65792.witness_represents⟩
