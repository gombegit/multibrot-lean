/-
Joint true fat/thin prior registry on ONE chosen original
source cap and one genuine earlier MarkedReturn. All side
marks, true pruned source/target rings and the complete
refined inverse-island palette are realized on that same
source. No global injectivity of physical Q is used.

The only paid physical return degree is e=d^(s*q_prev).
The long local depth s and both relative child lengths are
bounded. Source-only, fresh kernel verification pending.
-/
module
public import GeneralMultibrot.ActualDLOriginalThinStepThree
public import GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
public import GeneralMultibrot.ActualDLPrunedInverseConnected
public import GeneralMultibrot.ActualDLSewnThinNeighborGeometry
@[expose] public section
noncomputable section
open Set Function Topology Complex MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLPhysicalObstaclePalette GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ActualDLSewnThinNeighborGeometry GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPrunedInverseConnected GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLTwoThinChainSelection
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The registry retains actual geometry on the original
source rather than independent scalar budgets. -/
structure OriginalNoSpiralSourceRegistry {d:ℕ}{hd:2≤d}{c:ℂ}{Y K Wf Bbase:Set ℂ}
    (A:FilledEnd Y K)(Gf:FiniteFatPrefixGeometry hd c Wf Bbase)
    (M:ℝ)(Dmax m e Nmax:ℕ) where
  ι:Type
  finite:Fintype ι
  Z:ι→SewnStandardObstacleData A.D M Dmax m
  Fa:Fin 4→ι
  fatSource:∀j,(Z (Fa j)).K=A.H ''Gf.C (Gf.t j)
  fatWhole:∀j,(Z (Fa j)).T=A.H ''Wf
  count:Nat.card (sewnObstacleRegistryIndex Z)≤Nmax
  Jt:Type
  Jfinite:Finite Jt
  J:Jt→Set ℂ
  compact:∀j,IsCompact (J j)
  disj:Pairwise (fun j l=>Disjoint (J j) (J l))
  thin:Fin 2→Jt
  distinct:thin 0≠thin 1
  neighbor:∀j:Fin 2,SewnThinNeighborRegistryData Z Fa (A.H ''J (thin j))
  crossing:∀j:Fin 2,width volume (actualOtherIslandFamily A.D (fun l=>A.H ''J l) (thin j))≤ENNReal.ofReal ((e:ℝ)*M)
  Wcompact:IsCompact Wf
  Wconn:IsPreconnected Wf
  Wglobal:Wf⊆filledJuliaSet d c
  Wsub:Wf⊆K

/-- Combine the actual two thin constituent palettes and fat
palette. The two prunings must retain the actual critical
values, so each true sewn pruned cover has the specified
same physical degree. Finite counts then follow from the
actual inverse-petal census, not the full normalized lag. -/
theorem actual_original_no_spiral_source_registry_from_palettes
    {d n p q r s e:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {Z:MarkedReturnData d ((p*q)*r) c}
    {F:OriginalFatStagePacket (hd:=hd) O N}{k:Fin p}
    {Y Y' B K Ephys Bbase:Set ℂ}
    (Tr:OriginalPrunedTargets (n:=n) O N Z F k B)
    (V:OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr)
    (P:OriginalThinPetalFamily V)
    (A:FilledEnd Y K)(Bprev:FilledEnd Y' B)
    (Ret:MarkedReturn A Bprev ((criticalIter d c)^[p*s]) e)
    {x:ℂ}(hx:(criticalIter d c)^[p*s] x∈B)(hK:K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'B) x)
    (hBc:IsCompact B)(hBconn:IsConnected B)(hBfull:IsPreconnected Bᶜ)(hBn:B.Nontrivial)
    (hKG:K⊆filledJuliaSet d c)(hCV:Disjoint Y' (criticalValueSet d c (p*s)))
    {M:ℝ}{Dmax m:ℕ}(he:0<e)(heM:e≤Dmax)(heDy:(e:ℝ)≤2^m)
    (Df:RingCoordinates Bprev.D (Bprev.H ''Tr.Tf))(Dn:RingCoordinates Bprev.D (Bprev.H ''Tr.Tn))
    (Pf:PhysicalObstaclePalette (t:=p*s) hd c (W:=K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tf) A Bprev Df M Dmax m (Fin 4))
    (Pn:PhysicalObstaclePalette (t:=p*s) hd c (W:=K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tn) A Bprev Dn M Dmax m (Σv:Fin 2,P.ι v))
    (Gf:FiniteFatPrefixGeometry hd c (K∩((criticalIter d c)^[p*s])⁻¹'Tr.Tf) Bbase)
    (hF:∀j,Pf.source j=Gf.C (Gf.t j))
    (hF':∀j,Pf.source j=(F.C k).H.symm ''(F.fat k).R (fatIndex q j))
    (hN:∀v i,Pn.source ⟨v,i⟩=P.U v i)
    {κ:Type}[Finite κ](J:κ→Set ℂ)(thin:Fin 2→κ)
    (hJ:∀a,IsCompact (J a))(hDis:Pairwise (fun a b=>Disjoint (J a) (J b)))
    (hThin:thin 0≠thin 1)(hNames:∀j,J (thin j)=V.E j)
    (hBudget:∀j,width volume (actualOtherIslandFamily A.D (fun a=>A.H ''J a) (thin j))≤ENNReal.ofReal ((e:ℝ)*M)):
    Nonempty (OriginalNoSpiralSourceRegistry A Gf M Dmax m e ((4+2*r*d^s)*d*e)):=by
  classical
  let f:=criticalIter d c
  let Wf:=K∩(f^[p*s])⁻¹'Tr.Tf
  let Wn:=K∩(f^[p*s])⁻¹'Tr.Tn
  have hTfB:Tr.Tf⊆B:=Tr.fatGeom.2.2.2.2.1
  have hTnB:Tr.Tn⊆B:=Tr.thinGeom.2.2.2.2.1.trans hTfB
  obtain ⟨hWf,hWfc,_,_,_,_⟩:=actual_pruned_inverse_connected hd hBc hBconn hBfull hBn Tr.fatGeom.1
    Tr.fatGeom.2.1 Tr.fatGeom.2.2.1 Tr.fatGeom.2.2.2.1 hTfB (Tr.retained (p*s)).1 hx hK
  obtain ⟨hWn,hWnc,_,_,_,_⟩:=actual_pruned_inverse_connected hd hBc hBconn hBfull hBn Tr.thinGeom.1
    Tr.thinGeom.2.1 Tr.thinGeom.2.2.1 Tr.thinGeom.2.2.2.1 hTnB (Tr.retained (p*s)).2 hx hK
  obtain ⟨Zf,hZf⟩:=actual_palette_obstacles_on_pruned_source hd hc A Bprev Ret he heM heDy hBc hBconn hBfull hBn hKG
    Tr.fatGeom.1 Tr.fatGeom.2.1 Tr.fatGeom.2.2.1 Tr.fatGeom.2.2.2.1 hTfB hx hK hCV (Tr.retained (p*s)).1 Df Pf
  obtain ⟨Zn,hZn⟩:=actual_palette_obstacles_on_pruned_source hd hc A Bprev Ret he heM heDy hBc hBconn hBfull hBn hKG
    Tr.thinGeom.1 Tr.thinGeom.2.1 Tr.thinGeom.2.2.1 Tr.thinGeom.2.2.2.1 hTnB hx hK hCV (Tr.retained (p*s)).2 Dn Pn
  let ι:=Fin 4⊕(Σv:Fin 2,P.ι v)
  let JZ:ι→SewnStandardObstacleData A.D M Dmax m:=Sum.elim Zf Zn
  let Fa:Fin 4→ι:=Sum.inl
  have hSideCount:∀a,(JZ a).targetN≤d:=by
    intro a
    rcases a with a|a
    · exact (hZf a).2.2.2.2.choose.le
    · exact (hZn a).2.2.2.2.choose.le
  have hDeg:∀a,(JZ a).D≤e:=by
    intro a
    rcases a with a|a
    · exact (hZf a).2.2.2.1.le
    · exact (hZn a).2.2.2.1.le
  letI (v:Fin 2):Finite (P.ι v):=P.finite v
  letI (v:Fin 2):Fintype (P.ι v):=Fintype.ofFinite _
  have hCountSigma:Fintype.card (Σv:Fin 2,P.ι v)≤2*r*d^s:=by
    rw [Fintype.card_sigma]
    have hCard:∀v,Fintype.card (P.ι v)≤r*d^s:=fun v=>by simpa only [Nat.card_eq_fintype_card] using P.card v
    calc
      (∑v:Fin 2,Fintype.card (P.ι v))≤∑_v:Fin 2,r*d^s:=Finset.sum_le_sum (fun v _=>hCard v)
      _=2*r*d^s:=by simp [Nat.mul_assoc]
  have hCount:Fintype.card ι≤4+2*r*d^s:=by
    change Fintype.card (Fin 4⊕(Σv:Fin 2,P.ι v))≤_
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have hAll:Nat.card (sewnObstacleRegistryIndex JZ)≤(4+2*r*d^s)*d*e:=by
    rw [Nat.card_eq_fintype_card]
    exact (actual_sewn_registry_card_le JZ d e hSideCount hDeg).trans
      (Nat.mul_le_mul_right e (Nat.mul_le_mul_right d hCount))
  have hNear(v:Fin 2):Nonempty (SewnThinNeighborRegistryData JZ Fa (A.H ''J (thin v))):=by
    rw [hNames v]
    let G:=V.contacts v
    let j: P.ι v→ι:=fun l=>Sum.inr ⟨v,l⟩
    exact actual_sewn_thin_neighbor_registry hc A hWn hWnc.isPreconnected (inter_subset_left.trans hKG)
      inter_subset_left (V.geom v).2.1 (V.geom v).2.2.1.isPreconnected (V.physicalIn v).2
      JZ Fa (P.U v) j (fun l=>by rw[←hN];exact Pn.sg ⟨v,l⟩) (P.whole v)
      (fun l=>(P.facts v l).2.2.2.2.2.2.1)
      (fun l=>(hZn ⟨v,l⟩).1.trans (congrArg (fun W=>A.H ''W) (hN v l)))
      (fun l=>(hZn ⟨v,l⟩).2.1)
      G.left G.right
      ((hZf G.left).1.trans (congrArg (fun W=>A.H ''W) (hF' G.left)))
      ((hZf G.right).1.trans (congrArg (fun W=>A.H ''W) (hF' G.right)))
      G.leftSub G.rightSub G.R G.S G.Rmem G.Smem G.distinct G.disR G.disS
      G.closeR G.closeS G.sideR G.sideS
  exact ⟨⟨ι,inferInstance,JZ,Fa,fun l=>(hZf l).1.trans (congrArg (fun W=>A.H ''W) (hF l)),
    fun l=>(hZf l).2.1,hAll,κ,inferInstance,J,hJ,hDis,thin,hThin,
    fun l=>Classical.choice (hNear l),hBudget,hWf,hWfc.isPreconnected,inter_subset_left.trans hKG,inter_subset_left⟩⟩

/-- Proven source geometry can be re-budgeted upward without
changing a single chosen side or physical island. -/
def OriginalNoSpiralSourceRegistry.enlargeCount
    {d:ℕ}{hd:2≤d}{c:ℂ}{Y K Wf Bbase:Set ℂ}{A:FilledEnd Y K}
    {Gf:FiniteFatPrefixGeometry hd c Wf Bbase}{M:ℝ}{Dmax m e N N':ℕ}
    (R:OriginalNoSpiralSourceRegistry A Gf M Dmax m e N)(h:N≤N'):
    OriginalNoSpiralSourceRegistry A Gf M Dmax m e N' where
  ι:=R.ι
  finite:=R.finite
  Z:=R.Z
  Fa:=R.Fa
  fatSource:=R.fatSource
  fatWhole:=R.fatWhole
  count:=R.count.trans h
  Jt:=R.Jt
  Jfinite:=R.Jfinite
  J:=R.J
  compact:=R.compact
  disj:=R.disj
  thin:=R.thin
  distinct:=R.distinct
  neighbor:=R.neighbor
  crossing:=R.crossing
  Wcompact:=R.Wcompact
  Wconn:=R.Wconn
  Wglobal:=R.Wglobal
  Wsub:=R.Wsub

end GeneralMultibrot.ActualALMeasuredSelection
