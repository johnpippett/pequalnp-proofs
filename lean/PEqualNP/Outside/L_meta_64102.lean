import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64102

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [5, 0]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [19, 12]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317089 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64102

theorem PEqualNP.Outside.L_meta_64102 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317089 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64102.witness, PEqualNP.Outside.L_meta_64102.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64102.witness_represents⟩
