import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73159

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [21, 5]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73159

theorem PEqualNP.Outside.L_meta_73159 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620197 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73159.witness, PEqualNP.Outside.L_meta_73159.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73159.witness_represents⟩
