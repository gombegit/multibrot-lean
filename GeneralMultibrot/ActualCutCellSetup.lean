/-
Private general-degree Multibrot. Genuine standard radial cuts and
all adjacent physical child-flower sectors inside a particular old
Jordan star cell. Every sector is assigned to exactly the adjacent
old dividing center by its actual upper boundary interval.
-/
module
public import GeneralMultibrot.ActualAnnularGateAssignment
public import GeneralMultibrot.ActualAnnularCutClosures

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualAnnularGateAssignment
open GeneralMultibrot.ActualAnnularOrderedGateCuts GeneralMultibrot.ActualAnnularCutClosures
open GeneralMultibrot.ActualJordanAnnularOuterLift
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualCutCellSetup
set_option maxHeartbeats 2000000

/-- The cuts and intervening sectors are defined from their actual
cover and real phases; all boundary incidence is retained. -/
structure CutCell {d:ℕ} (hd:2≤d) (c:ℂ) (X Ω K:Set ℂ) (H:ℝ) where
  m:ℕ
  pos:0<m
  R:ℂ→ℂ
  h:ℝ
  ann:AnnularStripCover h (Ω\K) R
  onto:∀y∈Ω\K,∃z∈verticalStrip h,R z=y
  fibers:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I
  low:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O
  r:ℕ→ℝ
  inc:∀i<m,r i<r (i+1)
  period:r m=r 0+1
  Q:ℝ→ℂ
  Qcontinuous:Continuous Q
  Qfrontier:∀s,Q s∈frontier Ω
  Qsurj:∀z∈frontier Ω,∃s,Q s=z
  Qfibers:∀s t:ℝ,Q s=Q t↔∃n:ℤ,t=s+n
  Qlimit:∀s:ℝ,Tendsto R (𝓝[verticalStrip h] ((h:ℂ)+(s:ℂ)*I)) (𝓝 (Q s))
  gate:Fin m≃↥(gatePairs hd c X Ω H)
  gatePoint:↥(gatePairs hd c X Ω H)→ℝ
  gateInterior:∀g,gatePoint g∈Ioo g.1.1 g.1.2
  gateUpper:∀i:Fin m,Q (r i)=physicalStrip hd c (H,gatePoint (gate i))
  lower:Fin m→ℂ
  lowerMem:∀i,lower i∈K
  lowerLimit:∀i:Fin m,Tendsto (fun t:ℝ=>R ((t:ℂ)+(r i:ℂ)*I)) (𝓝[>] 0) (𝓝 (lower i))
  b:Fin m≃↥(X∩frontier Ω)
  ownerArc:∀i:Fin m,(b i:ℂ)∈Q '' Ioo (r i) (r (i+1))
  ownerOnly:∀(i:Fin m)(x:ℂ),x∈X→(Q '' Ioo (r i) (r (i+1))∩star d hd c x).Nonempty→x=(b i:ℂ)
  cutCompact:∀i:Fin m,IsCompact (closure (R '' cutStrip h (r i)))
  cutConnected:∀i:Fin m,IsPreconnected (closure (R '' cutStrip h (r i)))
  cutExact:∀i:Fin m,closure (R '' cutStrip h (r i))=(R '' cutStrip h (r i))∪{lower i,Q (r i)}
  sectorOpen:∀i:Fin m,IsOpen (R '' cutSector h (r i) (r (i+1)))
  sectorSC:∀i:Fin m,IsSimplyConnected (R '' cutSector h (r i) (r (i+1)))
  sectorDisjoint:Pairwise (fun i j:Fin m=>Disjoint (R '' cutSector h (r i) (r (i+1))) (R '' cutSector h (r j) (r (j+1))))
  sectorPartition:(⋃i:Fin m,R '' cutSector h (r i) (r (i+1)))=(Ω\K)\⋃i:Fin m,R '' cutStrip h (r i)
  sectorTouch:∀i:Fin m,(b i:ℂ)∈closure (R '' cutSector h (r i) (r (i+1)))
  sectorUpper:∀i:Fin m,closure (R '' cutSector h (r i) (r (i+1)))∩frontier Ω⊆Q '' Icc (r i) (r (i+1))

def CutCell.cut {d:ℕ} {hd:2≤d} {c:ℂ} {X Ω K:Set ℂ} {H:ℝ} (B:CutCell hd c X Ω K H) (i:Fin B.m):Set ℂ:=
  closure (B.R '' cutStrip B.h (B.r i))

def CutCell.sector {d:ℕ} {hd:2≤d} {c:ℂ} {X Ω K:Set ℂ} {H:ℝ} (B:CutCell hd c X Ω K H) (i:Fin B.m):Set ℂ:=
  B.R '' cutSector B.h (B.r i) (B.r (i+1))

theorem actual_cut_cell_setup {d:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖)
    (hTwo:∃u v:ℝ,u∈oldAngles hd c X∧v∈oldAngles hd c X∧phaseAngle u≠phaseAngle v)
    (hJ:TauCeti.IsJordanDomain (cell d hd c X H a))
    {K:Set ℂ} (hK:IsCompact K) (hKU:K⊆cell d hd c X H a)
    {R:ℂ→ℂ} {h:ℝ} (A:AnnularStripCover h (cell d hd c X H a\K) R)
    (hs:∀y∈cell d hd c X H a\K,∃z∈verticalStrip h,R z=y)
    (hf:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O)
    (L:JordanOuterLift (cell d hd c X H a) K R h)
    {Bad:Set ℂ} (hBad:Bad.Finite) :
    ∃ B:CutCell hd c X (cell d hd c X H a) K H,∀i:Fin B.m,B.lower i∉Bad := by
  classical
  let Ω:=cell d hd c X H a
  let m:=Nat.card ↥(gatePairs hd c X Ω H)
  obtain ⟨Q,r,e,θ,l,hm,hQc,hQf,hQs,hQt,hQfib,hr,hrm,hθ,hCap,hL⟩:=
    actual_ordered_gate_cuts hd hc hH hX hOld hTwo hJ hK A hs hf hLow L hBad
  obtain ⟨b,hb,hbOnly⟩:=actual_gate_interval_assignment hd hc hH hX hOld hTwo hJ hQc hQf hQs hQfib hm r hr hrm e θ hθ hCap
  have hCut(i:Fin m):=actual_radial_cut_closure A hJ.isBounded (hL i).2 (hQt (r i))
  obtain ⟨hV,hDis,hPartition⟩:=actual_annular_standard_cut_partition A hs hf hm r hr hrm
  let B:CutCell hd c X Ω K H:={
    m:=m,pos:=hm,R:=R,h:=h,ann:=A,onto:=hs,fibers:=hf,low:=hLow,r:=r,inc:=hr,period:=hrm,
    Q:=Q,Qcontinuous:=hQc,Qfrontier:=hQf,Qsurj:=hQs,Qfibers:=hQfib,Qlimit:=hQt,
    gate:=e,gatePoint:=θ,gateInterior:=hθ,gateUpper:=hCap,
    lower:=l,lowerMem:=fun i=>(hL i).1.1,lowerLimit:=fun i=>(hL i).2,b:=b,ownerArc:=hb,ownerOnly:=hbOnly,
    cutCompact:=fun i=>(hCut i).1,cutConnected:=fun i=>(hCut i).2.1,cutExact:=fun i=>(hCut i).2.2,
    sectorOpen:=fun i=>(hV i).1,sectorSC:=fun i=>(hV i).2,sectorDisjoint:=hDis,sectorPartition:=hPartition,
    sectorTouch:=fun i=>actual_upper_interval_in_sector_closure A hQt (hb i),
    sectorUpper:=fun i=>actual_sector_upper_closure A hJ.isOpen hK hKU hLow hQt}
  exact ⟨B,fun i=>(hL i).1.2⟩

end GeneralMultibrot.ActualCutCellSetup
