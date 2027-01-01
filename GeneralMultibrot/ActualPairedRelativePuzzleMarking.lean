/-
The complete physical depth-m inverse portrait in two tracked actual
little fills is the same, with exact co-landing equivalence. The
normalized complete depth-m portraits are both indexed by that
same physical phase set; all phase limits and landing points are
actual and preserved, and no angular-label rotation is presumed.
-/
module
public import GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
public import GeneralMultibrot.ActualExactPreimageRayPhase

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualExactPreimageRayPhase GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualPairedRelativePuzzleMarking
set_option maxHeartbeats 4000000

theorem actual_common_full_pulled_physical_phases {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (S:StrongPairedReturn d hd a b n)
    (hx:ExactPeriodicPoint d a x n) (hy:ExactPeriodicPoint d b y n)
    (hΘ:actualLandedPhases d hd a x=actualLandedPhases d hd b y)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u) (m:ℕ):
    physicalFullPulledPhases S.base.left m x=physicalFullPulledPhases S.base.right m y:=by
  ext w
  constructor
  · intro hw
    obtain ⟨u,hu,hwU⟩:=mem_iUnion₂.1 hw
    have huB:u∈actualLandedPhases d hd b y:=hΘ ▸ hu
    have hE:=actual_common_physical_marked_lift_phases hd hq ha hb S hx hy hu.1 (hPer u hu) hu.2 huB.2 m
    exact mem_iUnion₂.2 ⟨u,huB,hE ▸ hwU⟩
  · intro hw
    obtain ⟨u,huB,hwU⟩:=mem_iUnion₂.1 hw
    have hu:u∈actualLandedPhases d hd a x:=hΘ.symm ▸ huB
    have hE:=actual_common_physical_marked_lift_phases hd hq ha hb S hx hy hu.1 (hPer u hu) hu.2 huB.2 m
    exact mem_iUnion₂.2 ⟨u,hu,hE.symm ▸ hwU⟩

/-- Model graph marking for a shared actual physical depth-m portrait.
All labels and correspondence data are genuine. Distinct stars match
by actual original rational lamination, not an assumed normalized
parameter pairing. -/
structure PairedPuzzleMarking {d n:ℕ} {hd:2≤d} {a b:ℂ}
    (S:StrongPairedReturn d hd a b n) (Ca:ModelChart S.base.left) (Cb:ModelChart S.base.right)
    (x y:ℂ) (m:ℕ) where
  X : Set ℂ
  Fin : X.Finite
  Xleft : X=physicalFullPulledPhases S.base.left m x
  Xright : X=physicalFullPulledPhases S.base.right m y
  za : X→ℂ
  zb : X→ℂ
  qa : X→ℂ
  qb : X→ℂ
  unit : ∀i:X,‖(i:ℂ)‖=1
  qaUnit : ∀i:X,‖qa i‖=1
  qbUnit : ∀i:X,‖qb i‖=1
  qaInj : Injective qa
  qbInj : Injective qb
  qaRange : range qa=pulledPhases d m (actualLandedPhases d hd Ca.a (Ca.J x))
  qbRange : range qb=pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))
  zaK : ∀i:X,za i∈littleFill S.base.left.L
  zbK : ∀i:X,zb i∈littleFill S.base.right.L
  zaRet : ∀i:X,((criticalIter d a)^[n])^[m] (za i)=x
  zbRet : ∀i:X,((criticalIter d b)^[n])^[m] (zb i)=y
  zaLand : ∀i:X,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a i) (𝓝[>] 0) (𝓝 (za i))
  zbLand : ∀i:X,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b i) (𝓝[>] 0) (𝓝 (zb i))
  qaLand : ∀i:X,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a (qa i)) (𝓝[>] 0) (𝓝 (Ca.J (za i)))
  qbLand : ∀i:X,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Cb.a (qb i)) (𝓝[>] 0) (𝓝 (Cb.J (zb i)))
  qaLim : ∀i:X,Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a i t))) (𝓝[>] 0) (𝓝 (qa i))
  qbLim : ∀i:X,Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b i t))) (𝓝[>] 0) (𝓝 (qb i))
  stars : ∀i j:X,za i=za j↔zb i=zb j
  two : ∀i:X,∃j:X,j≠i∧za j=za i
  awayA : ∀i:X,∀k:ℕ,criticalOrbit d a k≠za i
  awayB : ∀i:X,∀k:ℕ,criticalOrbit d b k≠zb i

theorem actual_complete_relative_puzzle_marking {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (S:StrongPairedReturn d hd a b n) (Ca:ModelChart S.base.left) (Cb:ModelChart S.base.right)
    (hx:x∈littleFill S.base.left.L) (hy:y∈littleFill S.base.right.L)
    (hxP:ExactPeriodicPoint d a x n) (hyP:ExactPeriodicPoint d b y n)
    (hΘ:actualLandedPhases d hd a x=actualLandedPhases d hd b y)
    (hPer:∀u∈actualLandedPhases d hd a x,u^(d^(n*q))=u)
    (hTwo:∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v)
    (H0a H0b:ℂ→ℂ)
    (hBijA:BijOn H0a (actualLandedPhases d hd a x) (actualLandedPhases d hd Ca.a (Ca.J x)))
    (hBijB:BijOn H0b (actualLandedPhases d hd b y) (actualLandedPhases d hd Cb.a (Cb.J y)))
    (hLimA:∀u∈actualLandedPhases d hd a x,
      Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>] 0) (𝓝 (H0a u)))
    (hLimB:∀u∈actualLandedPhases d hd b y,
      Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>] 0) (𝓝 (H0b u)))
    (m:ℕ):Nonempty (PairedPuzzleMarking S Ca Cb x y m):=by
  classical
  let X:=physicalFullPulledPhases S.base.left m x
  have hXeq:X=physicalFullPulledPhases S.base.right m y:=actual_common_full_pulled_physical_phases hd hq ha hb S hxP hyP hΘ hPer m
  have hFin:X.Finite:=actual_physicalFullPulledPhases_finite S.base.hn hq S.base.left hPer m
  obtain ⟨Ha,hHa,hLA⟩:=actual_full_lift_labeling hd S.base.hn hq ha S.base.left Ca hx hxP H0a hBijA hPer hLimA m
  obtain ⟨Hb,hHb,hLB⟩:=actual_full_lift_labeling hd S.base.hn hq hb S.base.right Cb hy hyP H0b hBijB
    (fun u hu=>hPer u (hΘ.symm ▸ hu)) hLimB m
  have hExistA(i:X):∃z∈littleFill S.base.left.L,((criticalIter d a)^[n])^[m] z=x∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a i) (𝓝[>] 0) (𝓝 z):=by
    obtain ⟨u,hu,hN,hP,z,hz,hZ,hL⟩:=mem_iUnion₂.1 i.2
    exact ⟨z,hz,hZ,hL⟩
  have hExistB(i:X):∃z∈littleFill S.base.right.L,((criticalIter d b)^[n])^[m] z=y∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b i) (𝓝[>] 0) (𝓝 z):=by
    have he:(i:ℂ)∈physicalFullPulledPhases S.base.right m y:=hXeq ▸ i.2
    obtain ⟨u,hu,hN,hP,z,hz,hZ,hL⟩:=mem_iUnion₂.1 he
    exact ⟨z,hz,hZ,hL⟩
  choose za hzaK hzaR hzaL using hExistA
  choose zb hzbK hzbR hzbL using hExistB
  let qa(i:X):ℂ:=Ha i
  let qb(i:X):ℂ:=Hb i
  have hHb':BijOn Hb X (pulledPhases d m (actualLandedPhases d hd Cb.a (Cb.J y))):=hXeq.symm ▸ hHb
  have hU(i:X):(i:ℂ)∈eventualPhaseSet d (n*m) (n*q):=by
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.1 i.2
    exact ⟨hwN,by rw [hwP,hPer u hu]⟩
  have hStars(i j:X):za i=za j↔zb i=zb j:=by
    have he:=actual_eventual_lamination_of_indistinguishable hd (Nat.mul_pos S.base.hn hq) (hU i) (hU j) ha hb hCut
    constructor
    · intro h
      obtain ⟨w,h1,h2⟩:=he.1 ⟨za i,hzaL i,h.symm ▸ hzaL j⟩
      exact (tendsto_nhds_unique (hzbL i) h1).trans (tendsto_nhds_unique h2 (hzbL j))
    · intro h
      obtain ⟨w,h1,h2⟩:=he.2 ⟨zb i,hzbL i,h.symm ▸ hzbL j⟩
      exact (tendsto_nhds_unique (hzaL i) h1).trans (tendsto_nhds_unique h2 (hzaL j))
  have hTwo'(i:X):∃j:X,j≠i∧za j=za i:=by
    obtain ⟨u,hu,v,hv,hne⟩:=hTwo
    have hPick:∃t∈actualLandedPhases d hd a x,t≠(i:ℂ)^(d^(n*m)):=by
      by_cases he:u=(i:ℂ)^(d^(n*m))
      · exact ⟨v,hv,by rw [←he];exact hne.symm⟩
      · exact ⟨u,hu,he⟩
    obtain ⟨t,ht,htN⟩:=hPick
    obtain ⟨θ,hθ⟩:=exists_real_angle ht.1
    have hθL:θ∈landingAngles d hd a x:=by
      change Tendsto (rayPt _ a (phaseAngle θ)) _ _
      rw [hθ];exact ht.2
    have hZa:orbitPoint d a (za i) (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hzaR i
    obtain ⟨η,hη,hηP⟩:=iterate_preimage_of_landing_ray_exact_phase hd ha.1 hθL hZa
    have hηX:phaseAngle η∈X:=mem_iUnion₂.2 ⟨t,ht,norm_phaseAngle η,hηP.trans hθ,za i,hzaK i,hzaR i,hη⟩
    let j:X:=⟨phaseAngle η,hηX⟩
    have hNe:j≠i:=by
      intro he
      exact htN ((congrArg (fun v:ℂ=>v^(d^(n*m))) (congrArg Subtype.val he)).symm.trans (hηP.trans hθ) |>.symm)
    exact ⟨j,hNe,tendsto_nhds_unique (hzaL j) hη⟩
  have hAx(i:X):∀k:ℕ,criticalOrbit d a k≠za i:=by
    have hz:orbitPoint d a (za i) (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hzaR i
    exact critical_orbit_cannot_meet_preperiodic ha S.base.hn (by rw [hz];exact hxP.periodic.2)
  have hBx(i:X):∀k:ℕ,criticalOrbit d b k≠zb i:=by
    have hz:orbitPoint d b (zb i) (n*m)=y:=by rw [orbitPoint,iterate_mul];exact hzbR i
    exact critical_orbit_cannot_meet_preperiodic hb S.base.hn (by rw [hz];exact hyP.periodic.2)
  refine ⟨⟨X,hFin,rfl,hXeq,za,zb,qa,qb,fun i=>(hU i).1,fun i=>(hHa.mapsTo i.2).1,fun i=>(hHb'.mapsTo i.2).1,
    (fun i j h=>Subtype.ext (hHa.injOn i.2 j.2 h)),(fun i j h=>Subtype.ext (hHb'.injOn i.2 j.2 h)),
    ?_,?_,hzaK,hzbK,hzaR,hzbR,hzaL,hzbL,
    (fun i=>(hLA i i.2).2.2 (za i) (hzaK i) (hzaR i) (hzaL i)),
    (fun i=>(hLB i (hXeq ▸ i.2)).2.2 (zb i) (hzbK i) (hzbR i) (hzbL i)),
    (fun i=>(hLA i i.2).2.1),(fun i=>(hLB i (hXeq ▸ i.2)).2.1),hStars,hTwo',hAx,hBx⟩⟩
  · have e:range qa=Ha '' X:=by
      ext p
      constructor
      · rintro ⟨i,rfl⟩
        exact mem_image_of_mem Ha i.2
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    exact e.trans hHa.image_eq
  · have e:range qb=Hb '' X:=by
      ext p
      constructor
      · rintro ⟨i,rfl⟩
        exact mem_image_of_mem Hb i.2
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩,rfl⟩
    exact e.trans hHb'.image_eq

end GeneralMultibrot.ActualPairedRelativePuzzleMarking
