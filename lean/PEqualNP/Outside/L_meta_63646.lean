import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63646

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [8, 16]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [20, 5]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098535 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63646

theorem PEqualNP.Outside.L_meta_63646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098535 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63646.witness, PEqualNP.Outside.L_meta_63646.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63646.witness_represents⟩
