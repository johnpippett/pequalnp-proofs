import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63206

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.and, [16, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950755 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63206

theorem PEqualNP.Outside.L_meta_63206 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950755 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63206.witness, PEqualNP.Outside.L_meta_63206.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63206.witness_represents⟩
