import Js.Temporal.Iso
import Js.Temporal.Round
import Js.Temporal.Duration

/-! Arithmetic on a wall-clock time: adding a time duration, the duration
between two times, and rounding to a unit. Each answers the days the
result overflows by alongside the time of day, as the specification's
Time Record carries them in `[[Days]]`. -/

namespace Js.Temporal

/-- AddTime: a time and a time duration, balanced. -/
def addTime (t : IsoTime) (timeDuration : Int) : Int × IsoTime :=
  IsoTime.ofNanoseconds (t.toNanoseconds + timeDuration)

/-- DifferenceTime: the time duration from `a` until `b`. -/
def differenceTime (a b : IsoTime) : Int := b.toNanoseconds - a.toNanoseconds

/-- RoundTime: a time rounded to `increment` of `unit`, which is a time
unit or `day`. Rounding to `day` answers midnight and the day count. -/
def roundTime (t : IsoTime) (increment : Int) (unit : TimeUnit) (mode : RoundingMode) :
    Int × IsoTime :=
  -- The specification rounds the part of the time at and below `unit`
  -- and balances it back onto the fields above; `upper` is those fields.
  let unitLength := unit.nanoseconds
  let upper := match unit with
    | .day | .hour => 0
    | .minute => t.hour * 3600000000000
    | .second => (t.hour * 60 + t.minute) * 60000000000
    | .millisecond => ((t.hour * 60 + t.minute) * 60 + t.second) * 1000000000
    | .microsecond =>
      (((t.hour * 60 + t.minute) * 60 + t.second) * 1000 + t.millisecond) * 1000000
    | _ => ((((t.hour * 60 + t.minute) * 60 + t.second) * 1000 + t.millisecond) * 1000
        + t.microsecond) * 1000
  let quantity := t.toNanoseconds - upper
  let rounded := roundToIncrement quantity (increment * unitLength) mode
  IsoTime.ofNanoseconds (upper + rounded)

end Js.Temporal
