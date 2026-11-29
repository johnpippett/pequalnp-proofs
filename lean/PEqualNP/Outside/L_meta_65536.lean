import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65536

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 5]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358371 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65536

theorem PEqualNP.Outside.L_meta_65536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20358371 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65536.witness, PEqualNP.Outside.L_meta_65536.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65536.witness_represents⟩
