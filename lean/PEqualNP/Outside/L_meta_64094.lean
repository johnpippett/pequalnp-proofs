import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64094

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17316961 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64094

theorem PEqualNP.Outside.L_meta_64094 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17316961 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64094.witness, PEqualNP.Outside.L_meta_64094.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64094.witness_represents⟩
