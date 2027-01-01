/- Actual original fat-chain and terminal closed-window geometry
suffice for every missed obstacle in a sewn prefix. The initial
or terminal point is allowed to lie on a fat obstacle; only
the missed case extracts two genuine distinct attaching sectors.
No independently selected endpoint ordinary marks. -/
module
public import GeneralMultibrot.ActualDLFatPrefixMissedContacts
public import GeneralMultibrot.ActualDLSewnObstacleFromPhysical
public import GeneralMultibrot.ActualDLSewnFatThinRegistry
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLSewnObstacleFromPhysical
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFatPrefixMissedContacts
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualFilledEndData
namespace GeneralMultibrot.ActualDLSewnFatPrefixGeometry
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The actual chain/closed-window geometry at the four fat
obstacles, with all selected physical continuum and boundary
incidences retained. The four actual indices can be chosen
q−1,q+1,2q−1,2q+1. -/
structure FatPrefixGeometry {d:ℕ}(hd:2≤d)(c:ℂ)(T B:Set ℂ) where
  C:ℕ→Set ℂ
  w:ℕ→ℂ
  V:Fin 4→RaySector hd c
  t:Fin 4→ℕ
  tPos:∀i,0<t i
  Bcompact:IsCompact B
  Bconnected:IsPreconnected B
  BT:B⊆T
  C0:C 0⊆B
  Cgeom:∀t,IsCompact (C t)∧IsConnected (C t)∧IsPreconnected (C t)ᶜ∧(C t).Nontrivial
  Csub:∀t,C t⊆T
  touch:∀t,C t∩C (t+1)={w t}
  disj:∀s t,s+2≤t→Disjoint (C s) (C t)
  baseTouch:∀t,0<t→B∩C t⊆{w (t-1)}
  vertex:∀i,(V i).x=w (t i)
  window:∀i,C (t i)∩closure (V i).reg={w (t i)}
  distinct:∀i,w (t i-1)≠w (t i)
  attached:∀i,Attached hd c (C (t i))

/-- Genuine missed-fat sewn prefix endpoint certificates, on the
same given original-plane physical initial and terminal points.
A terminal on the final petal does not require a strict-side mark
for that petal. -/
theorem actual_sewn_fat_prefix_missed_contacts {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {Y K T B:Set ℂ}(A:FilledEnd Y K)
    (hT:IsCompact T)(hTp:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)(hTK:T⊆K)
    (G:FatPrefixGeometry hd c T B)
    {M:ℝ}{Dmax m:ℕ}{ι:Type*}(Z:ι→SewnStandardObstacleData A.D M Dmax m)(F:Fin 4→ι)
    (hZK:∀i,(Z (F i)).K=A.H ''G.C (G.t i))(hZT:∀i,(Z (F i)).T=A.H ''T)
    {γ:Curve Ipar ℂ}(P:PhysicalPrefix A.D γ)
    {x y:ℂ}(hx:x∈B)(hy:y∈T)(hxP:P.g 0=A.H x)(hyP:P.g 1=A.H y)
    (hyWin:∀i,y∈closure (G.V i).reg):
    ∀i,¬P.hits (Z (F i)).K→Nonempty ((Z (F i)).Endpoints (P.g 0) (P.g 1)):=by
  intro i hNo
  have hxNo:x∉G.C (G.t i):=by
    intro h
    exact hNo ⟨0,by simp,by rw[hxP,hZK];exact mem_image_of_mem _ h⟩
  have hyNo:y∉G.C (G.t i):=by
    intro h
    exact hNo ⟨1,by simp,by rw[hyP,hZK];exact mem_image_of_mem _ h⟩
  obtain ⟨R,S,_,_,hne,hxR,hyS,hRk,hSk,hDisR,hDisS,hClR,hClS⟩:=
    actual_missed_fat_pair_contacts hc hT hTp hTG G.Bcompact G.Bconnected G.BT G.C G.w G.C0
      (fun t=>⟨(G.Cgeom t).1,(G.Cgeom t).2.1.isPreconnected⟩) G.Csub G.touch G.disj G.baseTouch
      (G.t i) (G.tPos i) (G.V i) (G.vertex i) (G.window i) (G.distinct i) (G.attached i)
      (show x∈B\G.C (G.t i) from ⟨hx,hxNo⟩) (show y∈T\G.C (G.t i) from ⟨hy,hyNo⟩) (hyWin i)
  rw[hxP,hyP]
  exact actual_sewn_obstacle_endpoints_from_physical hc A (G.Cgeom _).1 (G.Cgeom _).2.1 (G.Cgeom _).2.2.1
    (G.Cgeom _).2.2.2 (G.Csub _) hTK hTG (Z (F i)) (hZK i) (hZT i)
    R S hRk hSk hne hDisR hClR hDisS hClS ⟨G.BT hx,hxNo⟩ hxR ⟨hy,hyNo⟩ hyS

end GeneralMultibrot.ActualDLSewnFatPrefixGeometry
