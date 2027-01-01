/-
Actual thin registry contact constructor. The two genuine neighbor
fat hit positions lie in distinct real attached sectors of the
entire true thin inverse bush. Boundary bumping through the actual
finite inverse-petal union selects one registered petal, preserving
both physical hit positions and their distinct true sectors.
-/
module
public import GeneralMultibrot.ActualDLFatThinRegistry
public import GeneralMultibrot.ActualDLThinPetalExcursion
public import GeneralMultibrot.ActualDLDisjointAttachmentSectors

@[expose] public section
open Set Function Topology
open GeneralMultibrot
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLThinPetalExcursion GeneralMultibrot.ActualDLDisjointAttachmentSectors
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Real selected thin bush, finite physical inverse-petal family
already registered, and actual neighbor fat sector geometry. -/
structure ThinNeighborRegistryData {d:ℕ}{hd:2≤d}{c:ℂ}{U:Set ℂ}{M:ℝ}{Dmax m:ℕ}
    {ι:Type*}(Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(W:Set ℂ) where
  T:Set ℂ
  tCompact:IsCompact T
  tConn:IsPreconnected T
  tFilled:T⊆filledJuliaSet d c
  wCompact:IsCompact W
  wConn:IsPreconnected W
  wT:W⊆T
  count:ℕ
  petal:Fin count→ι
  unionEq:W=⋃i,(Z (petal i)).K
  tEq:∀i,(Z (petal i)).T=T
  a:ℂ
  attached:∀i,AttachedMarked hd c a (Z (petal i)).K
  left:Fin 4
  right:Fin 4
  leftT:(Z (F left)).K⊆T
  rightT:(Z (F right)).K⊆T
  L:RaySector hd c
  R:RaySector hd c
  lMark:L.x∈W
  rMark:R.x∈W
  distinct:L.x≠R.x
  lDis:Disjoint W L.reg
  rDis:Disjoint W R.reg
  lClose:closure L.reg∩W={L.x}
  rClose:closure R.reg∩W={R.x}
  leftSide:(Z (F left)).K⊆L.reg
  rightSide:(Z (F right)).K⊆R.reg

/-- Thin-petal selection from actual hits of the two required
neighbor fat obstacles, not an additional contact assumption. -/
theorem ThinNeighborRegistryData.actual_thin_petal_from_hits
    {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι:Type*}
    {Z:ι→StandardObstacleData hd c U M Dmax m}{F:Fin 4→ι}{W:Set ℂ}
    (T₀:ThinNeighborRegistryData Z F W)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)
    (hFat:∀i:Fin 4,P.hits (Z (F i)).K):
    ∃i:ι,(Z i).K⊆W∧∃a∈Icc (0:ℝ) 1,∃b∈Icc (0:ℝ) 1,
      a≠b∧Nonempty ((Z i).Endpoints (P.g a) (P.g b)):=by
  obtain ⟨a,ha,hPa⟩:=hFat T₀.left
  obtain ⟨b,hb,hPb⟩:=hFat T₀.right
  have hL:=T₀.leftSide hPa
  have hR:=T₀.rightSide hPb
  have haW:P.g a∈T₀.T\W:=⟨T₀.leftT hPa,fun h=>disjoint_left.1 T₀.lDis h hL⟩
  have hbW:P.g b∈T₀.T\W:=⟨T₀.rightT hPb,fun h=>disjoint_left.1 T₀.rDis h hR⟩
  have hD:Disjoint T₀.L.reg T₀.R.reg:=
    actual_disjoint_open_sectors_at_distinct_vertices hd hc T₀.distinct T₀.L.AB T₀.L.B1
      T₀.R.AB T₀.R.B1 T₀.L.Al T₀.L.Bl T₀.R.Al T₀.R.Bl
      (fun h=>disjoint_left.1 T₀.lDis T₀.rMark h) (fun h=>disjoint_left.1 T₀.rDis T₀.lMark h)
  have hne:a≠b:=fun he=>disjoint_left.1 hD hL (he.symm ▸ hR)
  let J:Fin T₀.count→Set ℂ:=fun i=>(Z (T₀.petal i)).K
  obtain ⟨i,R,S,_,hRS,hRk,hSk,hPR,hPS,hDR,hDS,hCR,hCS⟩:=
    actual_one_petal_distinct_excursion_contacts hc T₀.tCompact T₀.tConn T₀.tFilled
      T₀.wCompact T₀.wConn T₀.wT J (fun i=>(Z (T₀.petal i)).kCompact)
      T₀.unionEq T₀.attached T₀.L T₀.R T₀.lMark T₀.rMark T₀.distinct T₀.lDis T₀.rDis
      T₀.lClose T₀.rClose haW hbW hL hR
  have hKW:(Z (T₀.petal i)).K⊆W:=fun z hz=>T₀.unionEq.symm ▸ mem_iUnion.2 ⟨i,hz⟩
  refine ⟨T₀.petal i,hKW,a,ha,b,hb,hne,?_⟩
  exact ⟨⟨(T₀.tEq i).symm ▸ haW.1,(T₀.tEq i).symm ▸ hbW.1,R,S,hRk,hSk,hRS,hDR,hDS,hCR,hCS,hPR,hPS⟩⟩

/-- Actual FatThinContacts constructor: the fat end sectors and
true whole-thin neighbor geometry supply all thin contact
selection from the actual full fat hits. -/
theorem actual_fat_thin_contacts_from_thin_neighbors
    {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){U:Set ℂ}{M:ℝ}{Dmax m:ℕ}{ι κ:Type*}
    (Z:ι→StandardObstacleData hd c U M Dmax m)(F:Fin 4→ι)(K:κ→Set ℂ)(thin:Fin 2→κ)
    (G:∀j:Fin 2,ThinNeighborRegistryData Z F (K (thin j)))
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix U γ)
    (hFat:∀i,Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1))):
    FatThinContacts Z F K thin P:=
  ⟨hFat,fun j h=>(G j).actual_thin_petal_from_hits hc P h⟩

end GeneralMultibrot.ActualDLRealAttachment
