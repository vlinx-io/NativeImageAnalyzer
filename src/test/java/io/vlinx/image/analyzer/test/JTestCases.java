package io.vlinx.image.analyzer.test;

import org.junit.jupiter.api.Test;

import java.text.DateFormatSymbols;
import java.util.Calendar;
import java.util.GregorianCalendar;

public class JTestCases {

    @Test
    public void ghidraLoader() {


    }

    @Test
    public void calendar() {
        GregorianCalendar d = new GregorianCalendar();
        int today = d.get(Calendar.DAY_OF_MONTH);
        int month = d.get(Calendar.MONTH);

//        d.set(Calendar.DAY_OF_MONTH, 1);

        int weekday = d.get(Calendar.DAY_OF_WEEK);

        System.out.println(weekday);
        System.out.println(d.getFirstDayOfWeek());

        String[] weekdayNames = new DateFormatSymbols().getShortWeekdays();

        System.out.println(weekdayNames);
    }

}
