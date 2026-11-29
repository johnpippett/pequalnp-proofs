import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65156

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399719 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65156

theorem PEqualNP.Outside.L_meta_65156 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18399719 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65156.witness, PEqualNP.Outside.L_meta_65156.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65156.witness_represents⟩
