import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64100

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.and, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317027 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64100

theorem PEqualNP.Outside.L_meta_64100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17317027 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64100.witness, PEqualNP.Outside.L_meta_64100.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64100.witness_represents⟩
