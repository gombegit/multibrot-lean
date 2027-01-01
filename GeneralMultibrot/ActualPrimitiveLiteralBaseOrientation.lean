/- Literal orientation transfer through the actual finite base atlas
relabeling. Source-only. The arc lift maps, rectangle maps and widths
are not rechosen. Every measured forward row selects its actual
forward canonical representative by completeness and uniqueness. -/
module
public import GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
public import GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry
public import GeneralMultibrot.ActualPrimitivePhysicalDiagramJointPositive
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.CanonicalIntrinsicWidth
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveLiteralBaseAtlas
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation
set_option maxHeartbeats 6500000
section relabel
variable {ι σ:Type*}(E:σ≃ι){P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (x y:Arc P h)
def unrelabelArc (a:Arc (fun i=>P (E i)) (fun i=>h (E i))):Arc P h:=
  ⟨E a.e,E a.f,a.T,a.T',a.L,a.N⟩
theorem relabel_width:(relabelArc E x).wid=x.wid:=by
  unfold Arc.wid Arc.J
  simp only [relabelArc,E.apply_symm_apply]
theorem unrelabel_width(a:Arc (fun i=>P (E i)) (fun i=>h (E i))):(unrelabelArc E a).wid=a.wid:=rfl

theorem relabel_eqv_iff:(relabelArc E x).Eqv (relabelArc E y)↔x.Eqv y:=by
  unfold Arc.Eqv
  simp only[relabelArc,E.apply_symm_apply,E.symm.injective.eq_iff]
theorem relabel_rev (hp:∀i,0<h i):
    relabelArc E (x.rev hp)=(relabelArc E x).rev (fun i=>hp (E i)):=by
  cases x
  rfl
theorem relabel_unrelabel(a:Arc (fun i=>P (E i)) (fun i=>h (E i))):
    relabelArc E (unrelabelArc E a)=a:=by
  cases a with
  | mk e f T T' L N=>simp [relabelArc,unrelabelArc]
end relabel

section row
variable {p m:ℕ}[NeZero p]{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys Y N P h)
variable {raw:Fin m→Arc P h}(D:MeasuredCanonicalFamily H raw)
variable {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (idx:A.Arc→Fin m)(forward:A.Arc→Bool)
variable (hRep:∀α,b α=if forward α then raw (idx α) else (raw (idx α)).rev H.pos)
variable (hRev:∀α,idx (A.rev α)=idx α∧forward (A.rev α)= !(forward α))
variable (hDist:∀i j,i≠j→¬(raw i).Rel H.pos (raw j))
variable (hComp:∀c:Arc P h,c.e≠none→c.f≠none→2<c.wid→∃α,c.Eqv (b α)∧A.X α=c.wid-2)
variable (hDistinct:∀α β,α≠β→¬(b α).Eqv (b β))
include hRep hRev hDist hComp hDistinct in
theorem actual_literal_forward_row(j:Fin m)(he:(raw j).e≠none)(hf:(raw j).f≠none)(hpos:0<D.X j):
    ∃!α:A.Arc,idx α=j∧forward α=true∧b α=raw j:=by
  have hW:2<(raw j).wid:=by
    have h:=D.width_eq j
    rw[h,←(D.R j).wid] at hpos
    have hx:0<(raw j).wid-2:=by
      by_contra hn
      rw[max_eq_left (le_of_not_gt hn)] at hpos
      exact (lt_irrefl 0) hpos
    linarith
  obtain ⟨α,hα,hX⟩:=hComp (raw j) he hf hW
  have hIdx:idx α=j:=by
    by_contra hn
    apply hDist j (idx α) (Ne.symm hn)
    by_cases ha:forward α=true
    · exact Or.inl (by rw[hRep,if_pos ha] at hα;exact hα)
    · exact Or.inr (by rw[hRep,if_neg ha] at hα;exact hα)
  let α':=if forward α=true then α else A.rev α
  have ha':forward α'=true:=by
    by_cases ha:forward α=true
    · rw[show α'=α from if_pos ha];exact ha
    · rw[show α'=A.rev α from if_neg ha,(hRev α).2]
      cases h:forward α <;> simp_all
  have hi':idx α'=j:=by
    by_cases ha:forward α=true
    · rw[show α'=α from if_pos ha,hIdx]
    · rw[show α'=A.rev α from if_neg ha,(hRev α).1,hIdx]
  have hEq':b α'=raw j:=by rw[hRep,if_pos ha',hi']
  refine ⟨α',⟨hi',ha',hEq'⟩,?_⟩
  intro β hβ
  by_contra hn
  apply hDistinct β α' hn
  rw[hβ.2.2,hEq']
  exact Arc.Eqv.refl _
end row

section base
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOrientedBaseGeometry GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
variable {F G:ℂ→ℂ}{K L:Set ℂ}{Pc:PartTower F K}{Qc:PartTower G L}
variable (M:MarkedParts F G K L Pc Qc)
variable {p:ℕ}[NeZero p]{V:Set ℂ}{Kphase:Fin p→Set ℂ}
variable (e:Fin (Qc.P 0).n≃Fin p)(hE:∀i,(Qc.P 0).E i=Kphase (e i))
variable (C:PhysicalHoles V Kphase)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain V Kphase) (physicalF V Kphase) P h)
variable (Ex:EndExhaustion (U:=V) (K:=Kphase) P h)
variable {φ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (Kphase i) (φ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain V Kphase) (𝓝ˢ (Kphase i)) (θ i) (P (some i)) (h (some i)))
local notation "At"=>baseAtlas Qc e hE C H Ex hExt hUE
local notation "E₀"=>Equiv.optionCongr e
variable (O:ℂ≃ₜℂ)(hO:V=O ''ball 0 1)
variable (E:Fin (Pc.P 0).n→ℂ≃ₜℂ)(hCore:core F K 0=⋃i,disk E i)(hDisk:∀i,disk E i=(Pc.P 0).E i)
variable (BB:Fin (Pc.P 0).n→ℝ)(hB:∀i,1<BB i)(hSep:Pairwise (Disjoint on broad E BB))
variable {m:ℕ}{raw:Fin m→Arc P h}(D:MeasuredCanonicalFamily H raw)
variable {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (idx:A.Arc→Fin m)(forward:A.Arc→Bool)
variable (hRep:∀α,b α=if forward α then raw (idx α) else (raw (idx α)).rev H.pos)
variable (hRev:∀α,idx (A.rev α)=idx α∧forward (A.rev α)= !(forward α))
variable (hPos:∀α,0<D.X (idx α))
variable (hDistinct:∀α β,α≠β→¬(b α).Eqv (b β))
variable (lf rf:A.Arc→Fin p)(hL:∀α,(b α).e=some (lf α))(hR:∀α,(b α).f=some (rf α))
variable (hSwapL:∀α,lf (A.rev α)=rf α)(hSwapR:∀α,rf (A.rev α)=lf α)
variable (hComp:∀c:Arc P h,c.e≠none→c.f≠none→2<c.wid→∃α,c.Eqv (b α)∧A.X α=c.wid-2)

/- The actual oriented BaseGeometry uses the SAME base atlas charts,
rectangle maps and measured rows, reindexed by e. Its phase labels
are the previous ones transported by e.symm; reflection of the
nontrivial canonical class and widths is exact. -/
include hO hCore hDisk hB hSep hRep hRev hPos hDistinct hL hR hSwapL hSwapR hComp in
theorem actual_oriented_geometry_literal_base:
    Nonempty (OrientedMarks M V At E (fun α=>relabelArc E₀ (b α)) A.X A.rev
      (fun α=>e.symm (lf α)) (fun α=>e.symm (rf α))):=by
  let raw':Fin m→Arc (At).P (At).h:=fun j=>relabelArc E₀ (raw j)
  let D':MeasuredCanonicalFamily (At).H raw':=relabelMeasured Qc e hE H D
  let b':A.Arc→Arc (At).P (At).h:=fun α=>relabelArc E₀ (b α)
  have hRRep(α:A.Arc):b' α=if forward α then raw' (idx α) else (raw' (idx α)).rev (At).H.pos:=by
    by_cases he:forward α=true
    · rw[if_pos he];change relabelArc E₀ (b α)=relabelArc E₀ (raw (idx α))
      rw[hRep,if_pos he]
    · rw[if_neg he];change relabelArc E₀ (b α)=(relabelArc E₀ (raw (idx α))).rev (At).H.pos
      rw[hRep,if_neg he]
      exact relabel_rev E₀ _ H.pos
  have hP(α:A.Arc):0<D'.X (idx α):=hPos α
  have hD(α β:A.Arc)(hne:α≠β):¬(b' α).Eqv (b' β):=
    fun hEq=>hDistinct α β hne ((relabel_eqv_iff E₀ (b α) (b β)).1 hEq)
  have hl(α:A.Arc):(b' α).e=some (e.symm (lf α)):=by
    unfold b'
    change (E₀).symm (b α).e=some (e.symm (lf α))
    rw[hL]
    rfl
  have hr(α:A.Arc):(b' α).f=some (e.symm (rf α)):=by
    unfold b'
    change (E₀).symm (b α).f=some (e.symm (rf α))
    rw[hR]
    rfl
  have hComplete(c:Arc (At).P (At).h)(he:c.e≠none)(hf:c.f≠none)(hw:2<c.wid):
      ∃α,c.Eqv (b' α)∧A.X α=c.wid-2:=by
    let c₀:=unrelabelArc E₀ c
    have he₀:c₀.e≠none:=by
      intro hz
      apply he
      change E₀ c.e=none at hz
      exact (E₀).injective (by simpa using hz)
    have hf₀:c₀.f≠none:=by
      intro hz
      apply hf
      change E₀ c.f=none at hz
      exact (E₀).injective (by simpa using hz)
    obtain ⟨α,hα,hX⟩:=hComp c₀ he₀ hf₀ (show 2<(unrelabelArc E₀ c).wid from hw)
    have hlit:relabelArc E₀ c₀=c:=relabel_unrelabel E₀ c
    have hc: (relabelArc E₀ c₀).Eqv (b' α):=(relabel_eqv_iff E₀ c₀ (b α)).2 hα
    exact ⟨α,hlit ▸ hc,hX⟩
  exact actual_oriented_base_geometry M V At O hO E hCore hDisk BB hB hSep raw' D'
    b' A.X idx forward A.rev A.rev_rev hRev hRRep hP hD
    (fun α=>e.symm (lf α)) (fun α=>e.symm (rf α)) hl hr
    (fun α=>congrArg e.symm (hSwapL α)) (fun α=>congrArg e.symm (hSwapR α)) hComplete

end base
end GeneralMultibrot.ActualPrimitiveLiteralBaseOrientation
