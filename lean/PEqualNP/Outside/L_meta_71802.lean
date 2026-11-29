import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71802

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.and, [19, 10]⟩, ⟨GateOp.and, [19, 22]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.not, [25]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495814 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71802

theorem PEqualNP.Outside.L_meta_71802 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495814 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71802.witness, PEqualNP.Outside.L_meta_71802.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71802.witness_represents⟩
