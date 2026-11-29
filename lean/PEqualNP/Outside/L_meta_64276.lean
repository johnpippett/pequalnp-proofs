import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64276

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [14, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160867 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64276

theorem PEqualNP.Outside.L_meta_64276 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160867 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64276.witness, PEqualNP.Outside.L_meta_64276.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64276.witness_represents⟩
