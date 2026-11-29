import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65640

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [13, 1]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [16, 12]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [1, 21]⟩, ⟨GateOp.or, [3, 22]⟩, ⟨GateOp.or, [24, 2]⟩, ⟨GateOp.and, [23, 25]⟩], 26⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361575 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65640

theorem PEqualNP.Outside.L_meta_65640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361575 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65640.witness, PEqualNP.Outside.L_meta_65640.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65640.witness_represents⟩
