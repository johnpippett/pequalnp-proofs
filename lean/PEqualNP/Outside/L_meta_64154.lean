import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64154

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.and, [11, 6]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [15, 4]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126978 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64154

theorem PEqualNP.Outside.L_meta_64154 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126978 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64154.witness, PEqualNP.Outside.L_meta_64154.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64154.witness_represents⟩
