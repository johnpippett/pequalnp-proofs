import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64040

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [11, 13]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [16, 8]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284323 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64040

theorem PEqualNP.Outside.L_meta_64040 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284323 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64040.witness, PEqualNP.Outside.L_meta_64040.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64040.witness_represents⟩
