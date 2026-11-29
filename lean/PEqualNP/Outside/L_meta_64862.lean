import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64862

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331747 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64862

theorem PEqualNP.Outside.L_meta_64862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331747 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64862.witness, PEqualNP.Outside.L_meta_64862.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64862.witness_represents⟩
