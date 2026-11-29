import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64854

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [17, 3]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 13]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331713 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64854

theorem PEqualNP.Outside.L_meta_64854 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331713 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64854.witness, PEqualNP.Outside.L_meta_64854.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64854.witness_represents⟩
