import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63842

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046691 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63842

theorem PEqualNP.Outside.L_meta_63842 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046691 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63842.witness, PEqualNP.Outside.L_meta_63842.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63842.witness_represents⟩
