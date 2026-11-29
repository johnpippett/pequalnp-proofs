import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65098

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.and, [20, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398403 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65098

theorem PEqualNP.Outside.L_meta_65098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398403 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65098.witness, PEqualNP.Outside.L_meta_65098.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65098.witness_represents⟩
