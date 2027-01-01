/- Literal physical fine source after choosing the one simultaneous
positive contour in the corrected uniform fine setup. The source
atlas, primary buffer and finite smooth boundary traces are all
constructed for that exact physical marked domain and map. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPrimaryBufferProvider
public import GeneralMultibrot.ActualPrimitivePseudoTrimmedTarget
public import GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles
public import GeneralMultibrot.ActualPrimitivePseudoSourceContours
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoThinSourceHoles GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoTrimmedTarget GeneralMultibrot.ActualPrimitivePseudoSourceContours
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoChosenFineSource
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- Compact exhaustion uses the actual physical filters at all ends. -/
theorem actual_pseudo_compact_avoids_ends {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {C:Set ℂ}(hC:IsCompact C)(hSub:C⊆physicalDomain U K):
    ∀i,Cᶜ∈physicalF U K i:=by
  rintro (_|i)
  · exact ⟨C,fun _ hz=>(hSub hz).1,hC,subset_rfl⟩
  · exact hC.isClosed.isOpen_compl.mem_nhdsSet.2 (fun z hz hzC=>(hSub hzC).2 (mem_iUnion.2 ⟨i,hz⟩))

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M M':PseudoMarked d p c φ}
variable (O:Outer M)(O':Outer M')(hd:2≤d)(hp:2≤p)
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
variable {K:Fin p→Set ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (C:PhysicalHoles O.U K)(H:Sys (physicalDomain O.U K) (physicalF O.U K) P h)(L:LowSystem H)
variable (hO:((criticalIter d c∘φ)^[τ*p]) ⁻¹' O.U⊆O.U)
variable (hJ:∀i,TauCeti.IsJordanDomain (M.B i))(hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
variable (hSub:∀i,closure (M.B i)⊆O.U)(hOeq:O'.U=O.U)(hOldK:∀i,M.K i=M'.K i)
variable (hOldB:∀i,closure (M.B i)⊆M'.B i)
variable (z:Fin p→ℝ)(hz:∀i,0<z i∧z i<L.k (some i)/2)
variable (hPhase:∀i:ZMod p,M.K i=K (phase i)∧M.B i=M.K i∪P (some (phase i)) '' S (z (phase i))∧
  frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(z (phase i):ℂ)*I)) '' Icc 0 1)
variable (hFd:ContDiff ℝ 1 ((criticalIter d c∘φ)^[τ*p]))
variable (hDer:∀w,((criticalIter d c∘φ)^[τ*p]) w ∉ actualPseudoValues (criticalIter d c∘φ) (τ*p)→
  ∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt ((criticalIter d c∘φ)^[τ*p]) (E:ℂ→L[ℝ]ℂ) w)
variable (Cout:ℝ→ℂ)(hCoutd:∀t,DifferentiableAt ℝ Cout t)
  (hCoutm:∀t,Cout t∈frontier O.U)(hCoutf:Cout '' Icc 0 1=frontier O.U)

include hp C hO hJ hClosed hSub hOeq hOldK hOldB hz hPhase hFd hDer hCoutd hCoutm hCoutf in
/-- One actual physical chosen fine atlas, in the same corrected
marking as the finite metrics. The old primary collars and all
source frontiers have the real physical labels and coordinates. -/
theorem actual_pseudo_chosen_fine_source:
    let r:=cut z
    ∃E:trimmed H L (fun _=>0)≃ₜtrimmed H L r,
    ∃q:ℕ,∃e:Fin q≃M.level N₀,
    ∃Cs:PhysicalHoles (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val),
    ∃Ps:Option (Fin q)→ℂ→ℂ,∃hs:Option (Fin q)→ℝ,
    ∃Hs:Sys (physicalDomain (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val))
      (physicalF (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val)) Ps hs,
    ∃Es:EndExhaustion (U:=F₀ ⁻¹' O.U) (K:=fun i:Fin q=>closure (e i).val) Ps hs,
    ∃Ls:LowSystem Hs,∃nQ:ℕ,∃Q:Fin nQ→ℝ→ℂ,
        (∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)∧
        (∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)∧
        trimmed H L r=O.U\⋃i:ZMod p,closure (M.B i)∧
        (∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1)∧
        trimmed H L r⊆(actualPseudoValues (criticalIter d c∘φ) N₀)ᶜ∧
        physicalDomain (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val)⊆physicalDomain O.U K∧
        physicalDomain (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val)=
          F₀ ⁻¹' (trimmed H L r)∧
        Nonempty (PseudoPrimaryBuffer O hd (K:=K) e Hs Ls)∧
        (∀i t,DifferentiableAt ℝ (Q i) t)∧
        (∀Y:M.level N₀,frontier Y.val⊆⋃i,Q i '' Icc 0 1)∧
        (frontier (F₀ ⁻¹' O.U)⊆⋃i,Q i '' Icc 0 1):=by
  classical
  intro r
  have hr(i:Option (Fin p)):0≤r i∧r i<L.k i/2:=by
    cases i with
    |none=>exact ⟨le_rfl,half_pos (L.pos _)⟩
    |some i=>exact ⟨(hz i).1.le,(hz i).2⟩
  have hCompact:∀D:Set ℂ,IsCompact D→D⊆physicalDomain O.U K→∀i,Dᶜ∈physicalF O.U K i:=
    fun _ hD hDS=>actual_pseudo_compact_avoids_ends hD hDS
  obtain ⟨E,hE,hEi⟩:=actual_low_trim_homeomorph H L C.openDomain hCompact r hr
  have hV:trimmed H L r=O.U\⋃i:ZMod p,closure (M.B i):=
    actual_pseudo_trimmed_target_eq H L M z hz hPhase
  have hFr(i:ZMod p):frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1:=(hPhase i).2.2
  have hVreg:trimmed H L r⊆(actualPseudoValues (criticalIter d c∘φ) N₀)ᶜ:=by
    rw [hV]
    exact actual_pseudo_thin_target_regular (τ:=τ) O
  obtain ⟨q,e,⟨Cs⟩,hUbS,hUsS,hCS,hFS,hNS⟩:=
    actual_pseudo_thin_source_physical_holes (τ:=τ) O hd hp hJ hClosed hSub
  obtain ⟨Ps,hs,Hs,hConnS,Es,_,_⟩:=actual_physical_end_system Cs hUbS hUsS hCS hFS hNS
  obtain ⟨Ls,⟨Buf⟩,hXY⟩:=actual_pseudo_primary_buffer_provider (τ:=τ)
    (O:=O) (hd:=hd) (K:=K) (e:=e) (Hₛ:=Hs) (Ex:=Es)
    (O':=O') (Cₛ:=Cs) (hO:=hO) (hK:=fun i=>(hPhase i).1) (hOeq:=hOeq) (hOldK:=hOldK) (hOldB:=hOldB)
  have he:physicalDomain (F₀ ⁻¹' O.U) (fun i:Fin q=>closure (e i).val)=F₀ ⁻¹' (trimmed H L r):=by
    calc
      _=F₀ ⁻¹' (O.U\⋃i:ZMod p,closure (M.B i)):=actual_pseudo_thin_source_preimage (τ:=τ) O hd e
      _=_:=congrArg (fun X:Set ℂ=>F₀ ⁻¹' X) hV.symm
  let co:ZMod p→ℝ→ℂ:=fun i x=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)
  have hHeight(i:ZMod p):r (some (phase i))<h (some (phase i)):=
    ((hz _).2).trans ((half_lt_self (L.pos _)).trans_le ((L.half _).trans (half_le_self (H.pos _).le)))
  have hCod(i:ZMod p)(x:ℝ):DifferentiableAt ℝ (co i) x:=by
    let k:ℝ→ℂ:=fun x=>(x:ℂ)+(r (some (phase i)):ℂ)*I
    have hk:DifferentiableAt ℝ k x:=by unfold k;fun_prop
    have hMem:k x∈S (h (some (phase i))):=by
      have hIm:(k x).im=r (some (phase i)):=by simp [k]
      change 0<(k x).im∧(k x).im<h (some (phase i))
      rw [hIm]
      exact ⟨(hz _).1,hHeight i⟩
    exact (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds hMem)).restrictScalars ℝ).comp x hk
  have hCom(i:ZMod p)(x:ℝ):co i x∈frontier (M.B i):=by
    rw [hFr]
    let j:ℤ:=⌊x⌋
    have hj:x-(j:ℝ)∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨x-(j:ℝ),hj,?_⟩
    let u:ℂ:=((x-(j:ℝ):ℝ):ℂ)+(r (some (phase i)):ℂ)*I
    have hS:u∈S (h (some (phase i))):=by
      have hu:u.im=r (some (phase i)):=by simp [u]
      change 0<u.im∧u.im<h (some (phase i))
      rw [hu]
      exact ⟨(hz _).1,hHeight i⟩
    have heq:((x-(j:ℝ):ℝ):ℂ)+(r (some (phase i)):ℂ)*I+(j:ℂ)=(x:ℂ)+(r (some (phase i)):ℂ)*I:=by push_cast;ring
    change P (some (phase i)) u=P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)
    exact ((H.af _).per hS j).symm.trans (congrArg (P (some (phase i))) heq)
  obtain ⟨nQ,Q,hQd,hQsrc,hQout⟩:=actual_pseudo_source_frontiers_finite_contours (τ:=τ) O hd hFd hDer
    Cout hCoutd hCoutm hCoutf hClosed co hCod hCom (fun i=>(hFr i).symm)
  exact ⟨E,q,e,Cs,Ps,hs,Hs,Es,Ls,nQ,Q,hE,hEi,hV,hFr,hVreg,hXY,he,⟨Buf⟩,hQd,hQsrc,hQout⟩

end GeneralMultibrot.ActualPrimitivePseudoChosenFineSource
