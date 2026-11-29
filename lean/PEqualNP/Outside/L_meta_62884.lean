import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62884

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62884

theorem PEqualNP.Outside.L_meta_62884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62884.witness, PEqualNP.Outside.L_meta_62884.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62884.witness_represents⟩
