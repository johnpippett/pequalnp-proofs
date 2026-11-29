import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64112

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317159 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64112

theorem PEqualNP.Outside.L_meta_64112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317159 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64112.witness, PEqualNP.Outside.L_meta_64112.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64112.witness_represents⟩
