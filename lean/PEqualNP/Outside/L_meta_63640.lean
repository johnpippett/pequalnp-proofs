import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63640

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63640

theorem PEqualNP.Outside.L_meta_63640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63640.witness, PEqualNP.Outside.L_meta_63640.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63640.witness_represents⟩
