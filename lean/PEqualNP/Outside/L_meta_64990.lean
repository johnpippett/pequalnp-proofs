import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64990

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [14, 1]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [20, 15]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366823 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64990

theorem PEqualNP.Outside.L_meta_64990 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366823 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64990.witness, PEqualNP.Outside.L_meta_64990.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64990.witness_represents⟩
