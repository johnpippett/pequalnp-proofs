import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64838

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.or, [15, 5]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328805 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64838

theorem PEqualNP.Outside.L_meta_64838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18328805 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64838.witness, PEqualNP.Outside.L_meta_64838.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64838.witness_represents⟩
