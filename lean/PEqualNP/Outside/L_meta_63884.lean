import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63884

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [20, 17]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079393 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63884

theorem PEqualNP.Outside.L_meta_63884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079393 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63884.witness, PEqualNP.Outside.L_meta_63884.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63884.witness_represents⟩
