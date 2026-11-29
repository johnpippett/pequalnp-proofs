import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65124

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [18, 7]⟩, ⟨GateOp.or, [18, 1]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.and, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398658 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65124

theorem PEqualNP.Outside.L_meta_65124 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398658 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65124.witness, PEqualNP.Outside.L_meta_65124.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65124.witness_represents⟩
