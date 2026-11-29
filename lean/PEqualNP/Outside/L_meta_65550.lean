import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65550

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [4, 16]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [13, 19]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [22, 17]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359361 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65550

theorem PEqualNP.Outside.L_meta_65550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20359361 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65550.witness, PEqualNP.Outside.L_meta_65550.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65550.witness_represents⟩
