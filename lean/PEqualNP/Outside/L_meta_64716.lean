import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64716

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323649 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64716

theorem PEqualNP.Outside.L_meta_64716 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18323649 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64716.witness, PEqualNP.Outside.L_meta_64716.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64716.witness_represents⟩
