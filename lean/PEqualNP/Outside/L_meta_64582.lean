import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64582

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.and, [17, 7]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294981 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64582

theorem PEqualNP.Outside.L_meta_64582 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18294981 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64582.witness, PEqualNP.Outside.L_meta_64582.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64582.witness_represents⟩
