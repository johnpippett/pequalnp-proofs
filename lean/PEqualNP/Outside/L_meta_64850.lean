import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64850

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [19, 10]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [5, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18330983 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64850

theorem PEqualNP.Outside.L_meta_64850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18330983 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64850.witness, PEqualNP.Outside.L_meta_64850.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64850.witness_represents⟩
