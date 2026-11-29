import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64768

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325767 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64768

theorem PEqualNP.Outside.L_meta_64768 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18325767 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64768.witness, PEqualNP.Outside.L_meta_64768.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64768.witness_represents⟩
