import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65450

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20354147 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65450

theorem PEqualNP.Outside.L_meta_65450 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20354147 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65450.witness, PEqualNP.Outside.L_meta_65450.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65450.witness_represents⟩
