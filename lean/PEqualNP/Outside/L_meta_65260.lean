import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65260

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [14, 1]⟩, ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [20, 13]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446881 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65260

theorem PEqualNP.Outside.L_meta_65260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446881 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65260.witness, PEqualNP.Outside.L_meta_65260.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65260.witness_represents⟩
