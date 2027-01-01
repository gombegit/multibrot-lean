/- The exact whole thin sewn complement over the actual
selected outer target trim. The source domain is the actual
connected proper inverse of that outer disk, with all genuine
marked thin inner holes. Its map to the exact physical target
trim is a proper covering, not a symbolic segment projection. -/
module
public import GeneralMultibrot.ActualALSewnOuterInverse
public import GeneralMultibrot.ActualALSewnThinEndSystem
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALSewnThinEndSystem GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualALProperTrimCover
set_option maxHeartbeats 3300000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
local notation "Hole"=>Disk D w M
variable (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
variable (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
variable (hVDis:Pairwise (Disjoint on fun i=>closure (M.V i)))
variable {V:Set ℂ}(hVB:V⊆B.D)(hIn:∀i,closure (M.V i)⊆V)
local notation "Uₛ"=>region A.D V R.G
def thinTarget (V:Set ℂ):Set ℂ:=V\⋃i,closure (M.V i)
def thinSource (V:Set ℂ):Set ℂ:=region A.D V R.G\⋃i:Hole,closedDisk D w M i

include hd hJ hJV hReg in
theorem actual_trim_source_exact:
    thinSource D w M V=A.D∩R.G⁻¹'(thinTarget D w M V):=by
  have h:=actual_source_thin_complement D w M hd hJ hJV hReg
  ext z;constructor
  · rintro ⟨⟨hzU,hzV⟩,hzK⟩
    have he:z∈A.D∩R.G⁻¹'(B.D\⋃i:ZMod p,closure (M.V i)):=h ▸ (show z∈A.D\⋃I:Hole,closedDisk D w M I from ⟨hzU,hzK⟩)
    exact ⟨hzU,hzV,he.2.2⟩
  · rintro ⟨hzU,hzV,hzK⟩
    refine ⟨⟨hzU,hzV⟩,?_⟩
    exact (show z∈A.D\⋃I:Hole,closedDisk D w M I from h.symm ▸
      (show z∈A.D∩R.G⁻¹'(B.D\⋃i:ZMod p,closure (M.V i)) from ⟨hzU,R.maps hzU,hzK⟩)).2

include hd hJ hJV hReg hVB in
/-- Actual proper restriction of the genuine return map, from
the same entire thin source to the same entire thin target. -/
theorem actual_trim_return_cover (hPunct:punctures R⊆⋃i:ZMod p,closure (M.V i)):
    let X:=thinSource D w M V
    let Y:=thinTarget D w M V
    ∃hm:MapsTo R.G X Y,IsCoveringMap hm.restrict∧IsProperMap hm.restrict:=by
  intro X Y
  have he:X=A.D∩R.G⁻¹'Y:=actual_trim_source_exact D w M hd hJ hJV hReg
  have hYT:Y⊆target R:=fun z hz=>⟨hVB hz.1,fun h=>hz.2 (hPunct h)⟩
  let Y₀:Set ↥(target R):=Subtype.val ⁻¹'Y
  let X₀:Set ↥(source R):=proj R ⁻¹'Y₀
  let m:MapsTo R.G X Y:=fun z hz=>(he ▸ hz).2
  let E:X≃ₜX₀:={
    toFun:=fun z=>⟨⟨z, (show (z:ℂ)∈A.D∩R.G⁻¹'Y from he ▸ z.2).1, hYT (m z.2)⟩,m z.2⟩
    invFun:=fun z=>⟨z.1.1,he.symm ▸ (show z.1.1∈A.D∩R.G⁻¹'Y from ⟨z.1.2.1,z.2⟩)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    continuous_toFun:=by fun_prop
    continuous_invFun:=by fun_prop }
  let F:Y≃ₜY₀:={
    toFun:=fun y=>⟨⟨y,hYT y.2⟩,y.2⟩
    invFun:=fun y=>⟨y.1.1,y.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl
    continuous_toFun:=by fun_prop
    continuous_invFun:=by fun_prop }
  let G:=Y₀.restrictPreimage (proj R)
  have hG:IsCoveringMap G:=D.cover.restrictPreimage Y₀
  have hGp:IsProperMap G:=D.proper.restrictPreimage Y₀
  have hEq:m.restrict=F.symm∘G∘E:=rfl
  exact ⟨m,hEq.symm ▸ ((hG.comp_homeomorph E).homeomorph_comp F.symm),
    hEq.symm ▸ (F.symm.isProperMap.comp (hGp.comp E.isProperMap))⟩

include hd hJ hJV hReg hVDis hIn in
/-- Actual marked universal system on the connected proper
source trim, with every physical thin-disk label preserved. -/
theorem actual_trim_source_end_system (hp:2≤p)(hUo:IsOpen Uₛ)(hUs:IsSimplyConnected Uₛ):
    ∃q:ℕ,∃E:Fin q≃Hole,let Kₛ:=fun i:Fin q=>closedDisk D w M (E i)
    ∃C:PhysicalHoles Uₛ Kₛ,∃(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
      Sys (physicalDomain Uₛ Kₛ) (physicalF Uₛ Kₛ) P h∧
      IsPreconnected (physicalDomain Uₛ Kₛ)∧EndExhaustion (U:=Uₛ) (K:=Kₛ) P h∧
      Turn (P none) (h none) 1∧(∀i,Turn (P (some i)) (h (some i)) (-1))∧
      physicalDomain Uₛ Kₛ=thinSource D w M V:=by
  letI:Finite Hole:=actual_disk_finite D w M
  letI:Fintype Hole:=Fintype.ofFinite _
  let q:=Fintype.card Hole
  let E:Fin q≃Hole:=(Fintype.equivFin _).symm
  have hI:Injective (fun i:ZMod p=>dk D w M i (M.primary i)):=fun i j he=>congrArg (fun I:Hole=>I.1) he
  have hq:2≤q:=hp.trans (by simpa only [ZMod.card] using Fintype.card_le_of_injective _ hI)
  let Kₛ:=fun i:Fin q=>closedDisk D w M (E i)
  have hGeo(i:Fin q):=actual_disk_physical_geometry D w M hd hJ hJV hReg (E i)
  have hAll(i:Fin q):Kₛ i⊆Uₛ:=by
    intro z hz
    have hm:z∈region A.D (closure (M.V (ov D w M (E i)))) R.G:=
      (actual_whole_closed_inverse D w M hd hJ hJV hReg _).symm ▸
        mem_iUnion.2 ⟨⟨E i,rfl⟩,hz⟩
    exact ⟨hm.1,hIn _ hm.2⟩
  let C:PhysicalHoles Uₛ Kₛ:=⟨hq,hUo,fun i=>(hGeo i).1,hAll,
    fun i j hn=>actual_disjoint_closed_disks D w M hd hJ hJV hReg hVDis (E.injective.ne hn)⟩
  have hUb:Bornology.IsBounded Uₛ:=A.Dbounded.subset inter_subset_left
  obtain ⟨P,h,H,hConn,Ex,hOut,hInner⟩:=actual_physical_end_system C hUb hUs
    (fun i=>(hGeo i).2.1) (fun i=>(hGeo i).2.2.1) (fun i=>(hGeo i).2.2.2.1)
  refine ⟨q,E,C,P,h,H,hConn,Ex,hOut,hInner,?_⟩
  have he:(⋃i:Fin q,Kₛ i)=⋃I:Hole,closedDisk D w M I:=by
    ext z;constructor
    · rintro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨E i,hi⟩
    · rintro hz;obtain ⟨I,hI⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨E.symm I,by simpa [Kₛ] using hI⟩
  change Uₛ\(⋃i,Kₛ i)=_
  rw[he];rfl

end GeneralMultibrot.ActualALProperTrimCover
