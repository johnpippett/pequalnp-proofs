import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65266

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.and, [14, 5]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [21, 16]⟩, ⟨GateOp.or, [5, 17]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446946 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65266

theorem PEqualNP.Outside.L_meta_65266 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446946 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65266.witness, PEqualNP.Outside.L_meta_65266.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65266.witness_represents⟩
