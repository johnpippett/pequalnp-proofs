import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65326

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 2]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.and, [16, 9]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.or, [11, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448231 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65326

theorem PEqualNP.Outside.L_meta_65326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19448231 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65326.witness, PEqualNP.Outside.L_meta_65326.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65326.witness_represents⟩
